use core::{cell::UnsafeCell, marker::PhantomData};

/// Unsafe: tread carefully!

/// GhostCell: A cell with ghost ownership.
///
/// Often, interior mutability in Rust is full of unsatisfying tradeoffs: thread safety,
/// generality of types, runtime overhead (both time and space) or even runtime failure, and so on.
/// GhostCell::borrow_mut shows that interior mutability can be made much nicer when you can take advantage
/// Rust's ownership information to avoid these issues, but the trick is unfortunately limited to
/// Cells where you have direct ownership.  Here, we extend this trick to Cells where you have
/// *logical* ownership, using the following techniques:
///
/// - Invariant lifetimes (to generate unforgeable, compile-time unique lifetime tokens).
/// - Higher rank lifetimes (to ensure code is parametric with respect to the chosen token).
/// - Ghost ownership (to allow ownership to be held by the token owner, rather than the value
///   itself).
///
/// The API works as follows: first, you create a ghost owner (within an appropriate scope).  Then,
/// you create cells that reference the ghost owner (they must reference exactly one ghost owner,
/// due to lifetime invariance, and no two ghost owners can be the same, due to lifetime
/// parametricity).  Finally, to access values at a given lifetime and mutability, you must first
/// borrow the owner with the same lifetime and mutability.  As a result, all of Rust's guarantees
/// about ownership and lifetimes flow from the owner to cells owned by the owner.
///
/// The methods provided by this type have been formally verified in Coq.

/// An invariant lifetime--required in order to make sure that a GhostCell can only belong to a single
/// ghost token.
#[derive(Clone, Copy, Default)]
struct InvariantLifetime<'id>(PhantomData<*mut &'id ()>);

impl<'id> InvariantLifetime<'id> {
    #[inline]
    const fn new() -> InvariantLifetime<'id> {
        InvariantLifetime(PhantomData)
    }
}

/// A ghost token.
///
/// Once created, a GhostToken can neither be cloned nor copied.
///
/// Note that GhostToken does not need to know which types it is protecting.  The reason for this is that
/// in order to do anything with a GhostCell<T>, both the owner *and* a reference to the GhostCell are
/// required.  Since a GhostCell inherits its trait markers (and other information) from the type of
/// data it is protecting, GhostToken does not need to know about it; it only needs to carry around
/// ownership information about the entire set.  For example, one could create a GhostCell<'id, Rc<T>>
/// and then send the owning GhostToken<'id> to another thread, but since one cannot actually send the
/// GhostCell to another thread, it is not possible to observe a race condition in this way.  Similarly,
/// one could not send a reference to a GhostCell<'id, GhostCell<T>> to another thread, so it wouldn't be
/// possible to observe races through its owning GhostToken<'id> even if the GhostToken<'id> were borrowed
/// immutably.
///
/// Observe that 'id is totally disjoint from T itself--it is only used as a unique compile-time
/// identifier for a set of Ts, and otherwise has no relationship to T.  This means that one can
/// create sets of Ts where T does not outlive the 'id--since you need a reference to a T *and* the
/// owning token in order to gain access to its interior, this should not cause unsoundness.
pub struct GhostToken<'id> {
    _marker: InvariantLifetime<'id>,
}

/// A ghost cell.
///
/// A ghost cell acts exactly like a T, except that its contents are inaccessible except through
/// its owning GhostToken.
#[derive(Default)]
#[repr(transparent)]
pub struct GhostCell<'id, T: ?Sized> {
    _marker: InvariantLifetime<'id>,
    value: UnsafeCell<T>,
}

/// As noted above, GhostToken<'id> does not need to worry about what types it is protecting, since
/// information about Send and Sync are already carried by the GhostCell<'id, T>.  Therefore, it's
/// always safe to send a GhostToken between threads.
unsafe impl<'id> Send for GhostToken<'id> {}

/// As noted above, GhostToken<'id> does not need to worry about what types it is protecting, since
/// information about Send and Sync are already carried by the GhostCell<'id, T>.  Therefore, it's
/// always safe to share a GhostToken between threads.
unsafe impl<'id> Sync for GhostToken<'id> {}

/// GhostCell<'id, T> implements Send iff T does.  This is safe because in order to access the T
/// mutably within a GhostCell<T>, you need both a mutable reference to its owning set and an immutable
/// reference to T, and both references must have the same lifetime.
unsafe impl<'id, T> Sync for GhostCell<'id, T> where T: Send + Sync {}

/// GhostCell<'id, T> implements Sync iff T is Send + Sync.  This is safe because in order to access the T
/// immutably within a GhostCell<T>, you need both an immutable reference to its owning set and an
/// immutable reference to T, and both references must have the same lifetime.
unsafe impl<'id, T> Send for GhostCell<'id, T> where T: Send {}

impl<'id> GhostToken<'id> {
    /// Create a new `GhostToken` with a particular lifetime identifier, `'id`.
    ///
    /// The passed function must be parametric with respect to its lifetime parameter; this
    /// guarantees that 'id is chosen by the scope function, not the user.  Because 'id is
    /// invariant with respect to GhostToken, and can't be chosen by the user to replicate an existing
    /// GhostToken, we know that 'id is unique per function call.
    #[inline]
    pub fn new<F, R>(f: F) -> R
    where
        F: for<'new_id> FnOnce(GhostToken<'new_id>) -> R,
    {
        // We choose the lifetime; it is definitely unique for each new instance of GhostToken.
        let token = GhostToken {
            _marker: InvariantLifetime::new(),
        };
        // Return the result of running f.  Note that the GhostToken itself can't be returned, because R
        // can't mention the lifetime 'id, so the GhostToken really does only exist within its scope.
        f(token)
    }

    /// Get an immutable reference to the item that lives for as long as the owning token is
    /// immutably borrowed.
    #[inline]
    pub fn borrow<'a, T>(&'a self, item: &'a GhostCell<'id, T>) -> &'a T {
        unsafe {
            // We know the token and lifetime are both borrowed at 'a, and the token is borrowed
            // immutably; therefore, nobody has a mutable reference to this token.  Therefore, any
            // items in the set that are currently aliased would have been legal to alias at &'a T
            // as well, so we can take out an immutable reference to any of them, as long as we
            // make sure that nobody else can take a mutable reference to any item in the set until
            // we're done.
            &*item.value.get()
        }
    }

    /// Get a mutable reference to the item that lives for as long as the owning token is mutably
    /// borrowed.
    #[inline]
    pub fn borrow_mut<'a, T>(&'a mut self, item: &'a GhostCell<'id, T>) -> &'a mut T {
        unsafe {
            // We know the token and lifetime are both borrowed at 'a, and the token is borrowed
            // mutably; therefore, nobody else has a mutable reference to this token.  As a result,
            // all items in the set are currently unaliased, so we can take out a mutable referecne
            // to any one of them, as lon as we make sure that nobody else can take a mutable
            // reference to any other item in the set until we're done.
            &mut *item.value.get()
        }
    }
}

impl<'id, T> From<T> for GhostCell<'id, T> {
    #[inline]
    fn from(t: T) -> Self {
        GhostCell::new(t)
    }
}

impl<'id, T> GhostCell<'id, T> {
    /// Creates a new cell that belongs to the token at lifetime 'id.  This consumes its value.  From
    /// this point on, the only way to access the inner value is by using a GhostToken with scope 'id.
    /// Since 'id is always chosen parametrically for Sets, and 'id is invariant for both the GhostCell
    /// and the GhostToken, if one chooses 'id to actually correspond to an existing GhostToken<'id>, that is the
    /// only GhostToken<'id> to which the GhostCell belongs.  Therefore, there is no way to access the value
    /// through more than one token at a time.
    ///
    /// As with GhostToken itself, note that 'id has no relationship to T--it is only used as a unique
    /// marker.
    ///
    /// A subtle point to make is around Drop.  If T's Drop implementation is run, and T has a
    /// reference to a GhostToken<'id>, it seems that since the invariant that GhostToken<'id> must be accessed
    /// mutably to get a mutable reference to the T inside a GhostCell<'id, T> is being bypassed, there
    /// could be a soundness bug here.  Fortunately, thanks to dropck, such pathological cases
    /// appear to be ruled out.  For example, this code will not compile:
    ///
    /// ```compile_fail
    /// use util::ghost_cell::{GhostToken, GhostCell};
    ///
    /// struct Foo<'a, 'id>(&'a GhostToken<'id>,
    ///                         GhostCell<'id,
    ///                              ::std::cell::GhostCell<Option<&'a Foo<'a, 'id>>>>)
    ///                              where 'id: 'a;
    ///
    /// impl<'a, 'id> Drop for Foo<'a, 'id> {
    ///     fn drop(&mut self) {
    ///         match self.0.get(&self.1).get() {
    ///             Some(ref foo) => {
    ///                 println!("Oops, have aliasing.");
    ///             },
    ///             None => {
    ///                 println!("Okay")
    ///             }
    ///         }
    ///     }
    /// }
    ///
    /// GhostToken::new(|token| {
    ///     let foo = Foo(&token, GhostCell::new(::std::cell::GhostCell::new(None)));
    ///     token.borrow(&foo.1).set(Some(&foo));
    /// });
    /// ```
    ///
    /// It will compile if the manual Drop implementation is removed, but only pathological Drop
    /// implementations are an issue here.  I believe there are two factors at work: one, in order
    /// to have a reference to a value, the token must outlive the reference.  Two, types must
    /// *strictly* outlive the lifetimes of things they reference if they have a nontrivial Drop
    /// implementation.  As a result, if there is any reference to a `GhostCell` containing the type
    /// being dropped from within the type being dropped, and it has a nontrivial Drop
    /// implementation, it will not be possible to complete the cycle.  To illustrate more clearly,
    /// this fails, too:
    ///
    /// ```compile_fail
    /// fn foo() {
    ///     struct Foo<'a>(::std::cell::GhostCell<Option<&'a Foo<'a>>>);
    ///
    ///     impl<'a> Drop for Foo<'a> {
    ///         fn drop(&mut self) {}
    ///     }
    ///
    ///     let foo = Foo(::std::cell::GhostCell::new(None));
    ///     foo.0.set(Some(&foo));
    /// }
    /// ```
    ///
    /// So any conceivable way to peek at a self-reference within a Drop implementation is probably
    /// covered.
    #[inline]
    pub const fn new(value: T) -> Self {
        GhostCell {
            _marker: InvariantLifetime::new(),
            value: UnsafeCell::new(value),
        }
    }

    /// Unwraps the value.
    #[inline]
    pub fn into_inner(self) -> T {
        self.value.into_inner()
    }
}

impl<'id, T: ?Sized> GhostCell<'id, T> {
    /// Returns a raw pointer to the underlying data in this cell.
    pub const fn as_ptr(&self) -> *mut T {
        self.value.get()
    }

    /// Returns a mutable reference to the underlying data.
    ///
    /// This call borrows `GhostCell` mutably (at compile-time) which guarantees that we possess the only reference.
    #[inline]
    pub fn get_mut(&mut self) -> &mut T {
        unsafe { &mut *self.value.get() }
    }

    /// Returns a `&mut GhostCell<'id, T>` from a `&mut T`
    #[inline]
    pub fn from_mut(t: &mut T) -> &mut Self {
        unsafe { &mut *(t as *mut T as *mut Self) }
    }
}

impl<'id, T> GhostCell<'id, [T]> {
    /// Returns a `&[GhostCell<'id, T>]` from a `&GhostCell<'id, [T]>`
    #[inline]
    pub fn as_slice_of_cells(&self) -> &[GhostCell<'id, T>] {
        unsafe { &*(self as *const GhostCell<'id, [T]> as *const [GhostCell<'id, T>]) }
    }
}

impl<'id, T: Clone> GhostCell<'id, T> {
    /// Convenience method to clone the GhostCell when T is Clone, as long as the token is available.
    #[inline]
    pub fn clone(&self, token: &GhostToken<'id>) -> Self {
        GhostCell::new(token.borrow(self).clone())
    }
}

impl<'id, T: ?Sized> AsMut<T> for GhostCell<'id, T> {
    #[inline]
    fn as_mut(&mut self) -> &mut T {
        self.get_mut()
    }
}
