use criterion::{black_box, criterion_group, criterion_main, Criterion};
use typed_arena::Arena as TypedArena;

mod ghost {
    use ghostcell_examples::{GhostCell, GhostToken};
    use std::{mem, rc::Rc};

    pub struct Node<'id, T> {
        data: T,
        next: Option<Rc<GhostCell<'id, Node<'id, T>>>>,
    }

    /// Create a linked list segment.
    pub fn init<'id>(list_size: u32) -> Rc<GhostCell<'id, Node<'id, u32>>> {
        let mut numbers = Node {
            data: 0,
            next: None,
        };

        for i in 1..list_size {
            numbers = Node {
                data: i,
                next: Some(Rc::new(GhostCell::new(numbers))),
            };
        }
        Rc::new(GhostCell::new(numbers))
    }

    /// Reverse the list.
    pub fn reverse<'id, T>(
        mut list: Rc<GhostCell<'id, Node<'id, T>>>,
        token: &mut GhostToken<'id>,
    ) -> Option<Rc<GhostCell<'id, Node<'id, T>>>> {
        let mut reversed = None;
        loop {
            let next = {
                let node = token.borrow_mut(&list);
                mem::replace(&mut node.next, reversed)
            };
            reversed = Some(list);
            if let Some(next) = next {
                list = next;
            } else {
                break;
            }
        }
        reversed
    }

    pub fn main(list_size: u32, print: impl Fn(&u32)) {
        GhostToken::new(|mut token| {
            let list = init(list_size);
            print_list(Some(&*list), &token, |n| print(n));
            let reversed = reverse(list, &mut token);
            print_list(reversed.as_deref(), &token, |n| print(n));
        });
    }

    pub fn print_list<'a, 'id, T>(
        mut list: Option<&'a GhostCell<'id, Node<'id, T>>>,
        token: &'a GhostToken<'id>,
        print: impl Fn(&T),
    ) {
        while let Some(node) = list {
            let node = token.borrow(&node);
            print(&node.data);
            list = node.next.as_deref();
        }
    }
}

mod arc_ghost {
    use ghostcell_examples::{GhostCell, GhostToken};
    use rayon::prelude::*;
    use std::{mem, sync::Arc};

    pub struct Node<'id, T> {
        data: T,
        next: Option<Arc<GhostCell<'id, Node<'id, T>>>>,
    }

    impl<'id, T> Drop for Node<'id, T> {
        fn drop(&mut self) {
            let mut this: Option<Arc<_>> = self.next.take();
            while let Some(node) = this.as_mut().and_then(Arc::get_mut) {
                this = node.get_mut().next.take();
            }
        }
    }

    /// Create a linked list segment.
    pub fn init<'id>(list_size: u32) -> Arc<GhostCell<'id, Node<'id, u32>>> {
        let mut numbers = Node {
            data: 0,
            next: None,
        };

        for i in 1..list_size {
            numbers = Node {
                data: i,
                next: Some(Arc::new(GhostCell::new(numbers))),
            };
        }
        Arc::new(GhostCell::new(numbers))
    }

    /// Reverse the list.
    pub fn reverse<'id, T>(
        mut list: Arc<GhostCell<'id, Node<'id, T>>>,
        token: &mut GhostToken<'id>,
    ) -> Option<Arc<GhostCell<'id, Node<'id, T>>>> {
        let mut reversed = None;
        loop {
            let next = {
                let node = token.borrow_mut(&list);
                mem::replace(&mut node.next, reversed)
            };
            reversed = Some(list);
            if let Some(next) = next {
                list = next;
            } else {
                break;
            }
        }
        reversed
    }

    pub fn main(list_size: u32, print: impl Fn(&u32)) {
        GhostToken::new(|mut token| {
            let list = init(list_size);
            print_list(Some(&*list), &token, |n| print(n));
            let reversed = reverse(list, &mut token);
            print_list(reversed.as_deref(), &token, |n| print(n));
        });
    }

    pub fn par_main(list_size: u32, print: impl Fn(&u32) + Sync) {
        GhostToken::new(|mut token| {
            let list = init(list_size);
            rayon::join(
                || print_list(Some(&*list), &token, |n| print(n)),
                || print_list(Some(&*list), &token, |n| print(n)),
            );
            let reversed = reverse(list, &mut token);
            print_list(reversed.as_deref(), &token, |n| print(n));
        });
    }

    pub fn print_list<'a, 'id, T>(
        mut list: Option<&'a GhostCell<'id, Node<'id, T>>>,
        token: &'a GhostToken<'id>,
        print: impl Fn(&T),
    ) {
        while let Some(node) = list {
            let node = token.borrow(&node);
            print(&node.data);
            list = node.next.as_deref();
        }
    }

    pub fn par_print_list<'a, 'id, T: Send + Sync>(
        num_threads: usize,
        list: &'a GhostCell<'id, Node<'id, T>>,
        token: &'a GhostToken<'id>,
        print: impl Fn(&T) + Sync,
    ) {
        (0..num_threads)
            .into_par_iter()
            .for_each(|_| print_list(Some(list), &token, |n| print(n)));
    }
}

mod arc_rwlock {
    use rayon::prelude::*;
    use std::{
        mem,
        sync::{Arc, RwLock},
    };

    pub struct Node<T> {
        data: T,
        next: Option<Arc<RwLock<Node<T>>>>,
    }

    impl<T> Drop for Node<T> {
        fn drop(&mut self) {
            let mut this: Option<Arc<_>> = self.next.take();
            while let Some(node) = this.as_mut().and_then(Arc::get_mut) {
                this = node.get_mut().ok().and_then(|node| node.next.take());
            }
        }
    }

    /// Create a linked list segment.
    pub fn init(list_size: u32) -> Arc<RwLock<Node<u32>>> {
        let mut numbers = Node {
            data: 0,
            next: None,
        };

        for i in 1..list_size {
            numbers = Node {
                data: i,
                next: Some(Arc::new(RwLock::new(numbers))),
            };
        }
        Arc::new(RwLock::new(numbers))
    }

    /// List cons.
    #[allow(unused)]
    pub fn cons<T>(head: T, tail: &Arc<RwLock<Node<T>>>) -> Arc<RwLock<Node<T>>> {
        Arc::new(RwLock::new(Node { data: head, next: Some(tail.clone()) }))
    }

    /// Reverse the list.
    pub fn reverse<T>(mut list: Arc<RwLock<Node<T>>>) -> Option<Arc<RwLock<Node<T>>>> {
        let mut reversed = None;
        loop {
            let next = {
                let mut node = list.write().unwrap();
                mem::replace(&mut node.next, reversed)
            };
            reversed = Some(list);
            if let Some(next) = next {
                list = next;
            } else {
                break;
            }
        }
        reversed
    }

    pub fn main(list_size: u32, print: impl Fn(&u32)) {
        let list = init(list_size);
        print_list(Some(&*list), |n| print(n));
        let reversed = reverse(list);
        print_list(reversed.as_deref(), |n| print(n));
    }

    pub fn par_main(list_size: u32, print: impl Fn(&u32) + Sync) {
        let list = init(list_size);
        rayon::join(
            || print_list(Some(&*list), |n| print(n)),
            || print_list(Some(&*list), |n| print(n)),
        );
        let reversed = reverse(list);
        print_list(reversed.as_deref(), |n| print(n));
    }

    pub fn print_list<T>(list: Option<&RwLock<Node<T>>>, print: impl Fn(&T)) {
        let mut next = if let Some(node) = list {
            let node = node.read().unwrap();
            print(&node.data);
            node.next.clone()
        } else {
            return;
        };
        while let Some(node) = next {
            let node = node.read().unwrap();
            print(&node.data);
            next = node.next.clone();
        }
    }

    pub fn par_print_list<T: Send + Sync>(
        num_threads: usize,
        list: &RwLock<Node<T>>,
        print: impl Fn(&T) + Sync,
    ) {
        (0..num_threads)
            .into_par_iter()
            .for_each(|_| print_list(Some(&list), |n| print(n)));
    }
}

mod arena {
    use ghostcell_examples::{GhostCell, GhostToken};
    use rayon::prelude::*;
    use std::mem;
    use typed_arena::Arena as TypedArena;

    pub struct Node<'arena, 'id, T> {
        data: T,
        next: Option<&'arena GhostCell<'id, Node<'arena, 'id, T>>>,
    }

    /// Create a linked list segment.
    pub fn init<'arena, 'id>(
        arena: &'arena mut TypedArena<Node<'arena, 'id, u32>>,
        list_size: u32,
    ) -> &'arena GhostCell<'id, Node<'arena, 'id, u32>> {
        let mut numbers = Node {
            data: 0,
            next: None,
        };

        for i in 1..list_size {
            numbers = Node {
                data: i,
                next: Some(GhostCell::from_mut(arena.alloc(numbers))),
            };
        }
        GhostCell::from_mut(arena.alloc(numbers))
    }

    /// Reverse the list.
    pub fn reverse<'arena, 'id, T>(
        mut list: &'arena GhostCell<'id, Node<'arena, 'id, T>>,
        token: &mut GhostToken<'id>,
    ) -> Option<&'arena GhostCell<'id, Node<'arena, 'id, T>>> {
        let mut reversed = None;
        loop {
            let next = {
                let node = token.borrow_mut(&list);
                mem::replace(&mut node.next, reversed)
            };
            reversed = Some(list);
            if let Some(next) = next {
                list = next;
            } else {
                break;
            }
        }
        reversed
    }

    pub fn main(list_size: u32, print: impl Fn(&u32) + Sync) {
        GhostToken::new(|mut token| {
            let mut arena = TypedArena::with_capacity(list_size as usize);
            let list = init(&mut arena, list_size);
            print_list(Some(&*list), &token, |n| print(n));
            let reversed = reverse(list, &mut token);
            print_list(reversed, &token, |n| print(n));
        });
    }

    pub fn par_main(list_size: u32, print: impl Fn(&u32) + Sync) {
        GhostToken::new(|mut token| {
            let mut arena = TypedArena::with_capacity(list_size as usize);
            let list = init(&mut arena, list_size);
            rayon::join(
                || print_list(Some(&*list), &token, |n| print(n)),
                || print_list(Some(&*list), &token, |n| print(n)),
            );
            let reversed = reverse(list, &mut token);
            print_list(reversed, &token, |n| print(n));
        });
    }

    pub fn par_inner(print: impl Fn(&u32) + Sync) {
        rayon::join(|| print(&0), || print(&0));
    }

    pub fn print_list<'arena, 'id, T>(
        mut list: Option<&GhostCell<'id, Node<'arena, 'id, T>>>,
        token: &GhostToken<'id>,
        print: impl Fn(&T),
    ) {
        while let Some(node) = list {
            let node = token.borrow(&node);
            print(&node.data);
            list = node.next;
        }
    }

    pub fn par_print_list<'arena, 'id, T: Send + Sync>(
        num_threads: usize,
        list: &GhostCell<'id, Node<'arena, 'id, T>>,
        token: &GhostToken<'id>,
        print: impl Fn(&T) + Sync,
    ) {
        (0..num_threads)
            .into_par_iter()
            .for_each(|_| print_list(Some(list), &token, |n| print(n)));
    }
}

mod cell_arena {
    use std::cell::Cell;
    use typed_arena::Arena as TypedArena;

    pub struct Node<'arena, T> {
        data: T,
        next: Cell<Option<&'arena Node<'arena, T>>>,
    }

    /// Create a linked list segment.
    pub fn init<'arena>(
        arena: &'arena mut TypedArena<Node<'arena, u32>>,
        list_size: u32,
    ) -> &'arena Node<'arena, u32> {
        let mut numbers = Node {
            data: 0,
            next: Cell::new(None),
        };

        for i in 1..list_size {
            numbers = Node {
                data: i,
                next: Cell::new(Some(arena.alloc(numbers))),
            };
        }
        arena.alloc(numbers)
    }

    /// Reverse the list.
    pub fn reverse<'arena, T>(
        mut list: &'arena Node<'arena, T>,
    ) -> Option<&'arena Node<'arena, T>> {
        let mut reversed = None;
        loop {
            let next = {
                let next = list.next.get();
                list.next.set(reversed);
                next
                // list.next.swap(reversed)
            };
            reversed = Some(list);
            if let Some(next) = next {
                list = next;
            } else {
                break;
            }
        }
        reversed
    }

    pub fn main(list_size: u32, print: impl Fn(&u32)) {
        let mut arena = TypedArena::with_capacity(list_size as usize);
        let list = init(&mut arena, list_size);
        print_list(Some(&*list), |n| print(n));
        let reversed = reverse(list);
        print_list(reversed, |n| print(n));
    }

    pub fn print_list<'arena, T>(mut list: Option<&Node<'arena, T>>, print: impl Fn(&T)) {
        while let Some(node) = list {
            print(&node.data);
            list = node.next.get();
        }
    }
}

mod refcell_arena {
    use std::cell::RefCell;
    use std::mem;
    use typed_arena::Arena as TypedArena;

    pub struct Node<'arena, T> {
        data: T,
        next: Option<&'arena RefCell<Node<'arena, T>>>,
    }

    /// Create a linked list segment.
    pub fn init<'arena>(
        arena: &'arena mut TypedArena<RefCell<Node<'arena, u32>>>,
        list_size: u32,
    ) -> &'arena RefCell<Node<'arena, u32>> {
        let mut numbers = Node {
            data: 0,
            next: None,
        };

        for i in 1..list_size {
            numbers = Node {
                data: i,
                next: Some(arena.alloc(RefCell::new(numbers))),
            };
        }
        arena.alloc(RefCell::new(numbers))
    }

    /// Reverse the list.
    pub fn reverse<'arena, T>(
        mut list: &'arena RefCell<Node<'arena, T>>,
    ) -> Option<&'arena RefCell<Node<'arena, T>>> {
        let mut reversed = None;
        loop {
            let next = {
                let mut node = list.borrow_mut();
                mem::replace(&mut node.next, reversed)
            };
            reversed = Some(list);
            if let Some(next) = next {
                list = next;
            } else {
                break;
            }
        }
        reversed
    }

    pub fn main(list_size: u32, print: impl Fn(&u32)) {
        let mut arena = TypedArena::with_capacity(list_size as usize);
        let list = init(&mut arena, list_size);
        print_list(Some(&*list), |n| print(n));
        let reversed = reverse(list);
        print_list(reversed, |n| print(n));
    }

    pub fn print_list<'arena, T>(
        mut list: Option<&'arena RefCell<Node<'arena, T>>>,
        print: impl Fn(&T),
    ) {
        while let Some(node) = list {
            let node = node.borrow();
            print(&node.data);
            list = node.next; // .as_ref();
        }
    }
}

mod rwlock_arena {
    use ghostcell_examples::{GhostCell, GhostToken};
    use rayon::prelude::*;
    use std::{mem, sync::RwLock};
    use typed_arena::Arena as TypedArena;

    pub struct Node<'arena, 'id, T> {
        data: T,
        next: Option<&'arena GhostCell<'id, Node<'arena, 'id, T>>>,
    }

    /// Create a linked list segment.
    pub fn init<'arena, 'id>(
        arena: &'arena mut TypedArena<Node<'arena, 'id, u32>>,
        list_size: u32,
    ) -> &'arena GhostCell<'id, Node<'arena, 'id, u32>> {
        let mut numbers = Node {
            data: 0,
            next: None,
        };

        for i in 1..list_size {
            numbers = Node {
                data: i,
                next: Some(GhostCell::from_mut(arena.alloc(numbers))),
            };
        }
        GhostCell::from_mut(arena.alloc(numbers))
    }

    /// Reverse the list.
    pub fn reverse<'arena, 'id, T>(
        mut list: &'arena GhostCell<'id, Node<'arena, 'id, T>>,
        token: &RwLock<GhostToken<'id>>,
    ) -> Option<&'arena GhostCell<'id, Node<'arena, 'id, T>>> {
        let mut token = token.write().unwrap();
        let mut reversed = None;
        loop {
            let next = {
                let node = token.borrow_mut(&list);
                mem::replace(&mut node.next, reversed)
            };
            reversed = Some(list);
            if let Some(next) = next {
                list = next;
            } else {
                break;
            }
        }
        reversed
    }

    pub fn main(list_size: u32, print: impl Fn(&u32) + Sync) {
        GhostToken::new(|token| {
            let token = RwLock::new(token);
            let mut arena = TypedArena::with_capacity(list_size as usize);
            let list = init(&mut arena, list_size);
            print_list(Some(&*list), &token, |n| print(n));
            let reversed = reverse(list, &token);
            print_list(reversed, &token, |n| print(n));
        });
    }

    pub fn par_main(list_size: u32, print: impl Fn(&u32) + Sync) {
        GhostToken::new(|token| {
            let token = RwLock::new(token);
            let mut arena = TypedArena::with_capacity(list_size as usize);
            let list = init(&mut arena, list_size);
            rayon::join(
                || print_list(Some(&*list), &token, |n| print(n)),
                || print_list(Some(&*list), &token, |n| print(n)),
            );
            let reversed = reverse(list, &token);
            print_list(reversed, &token, |n| print(n));
        });
    }

    pub fn print_list<'arena, 'id, T>(
        mut list: Option<&GhostCell<'id, Node<'arena, 'id, T>>>,
        token: &RwLock<GhostToken<'id>>,
        print: impl Fn(&T),
    ) {
        let token = token.read().unwrap();
        while let Some(node) = list {
            let node = token.borrow(&node);
            print(&node.data);
            list = node.next;
        }
    }

    pub fn par_print_list<'arena, 'id, T: Send + Sync>(
        num_threads: usize,
        list: &GhostCell<'id, Node<'arena, 'id, T>>,
        token: &RwLock<GhostToken<'id>>,
        print: impl Fn(&T) + Sync,
    ) {
        (0..num_threads)
            .into_par_iter()
            .for_each(|_| print_list(Some(list), &token, |n| print(n)));
    }
}

mod vector {
    use rayon::prelude::*;
    use std::{mem, usize};

    pub struct Node<T> {
        data: T,
        next: usize,
    }

    /// Create a linked list segment.
    pub fn init(list_size: u32) -> (Vec<Node<u32>>, usize) {
        let mut numbers = Vec::with_capacity(list_size as usize);
        numbers.push(Node {
            data: 0,
            next: usize::MAX,
        });

        for i in 1..list_size {
            numbers.push(Node {
                data: i,
                next: i as usize - 1,
            });
        }
        (numbers, list_size as usize - 1)
    }

    /// Reverse the list.
    pub fn reverse(mut index: usize, list: &mut [Node<u32>]) -> usize {
        let mut reversed = usize::MAX;
        loop {
            let next = {
                let node = &mut list[index];
                mem::replace(&mut node.next, reversed)
            };
            reversed = index;
            if usize::MAX != next {
                index = next;
            } else {
                break;
            }
        }
        reversed
    }

    pub fn main(list_size: u32, print: impl Fn(&u32) + Sync) {
        let (mut list, index) = init(list_size);
        print_list(index, &list, |n| print(n));
        let reversed = reverse(index, &mut list);
        print_list(reversed, &list, |n| print(n));
    }

    pub fn par_main(list_size: u32, print: impl Fn(&u32) + Sync) {
        let (mut list, index) = init(list_size);
        rayon::join(
            || print_list(index, &list, |n| print(n)),
            || print_list(index, &list, |n| print(n)),
        );
        let reversed = reverse(index, &mut list);
        print_list(reversed, &list, |n| print(n));
    }

    pub fn print_list<T>(mut index: usize, list: &[Node<T>], print: impl Fn(&T)) {
        while index != usize::MAX {
            let node = &list[index];
            print(&node.data);
            index = node.next;
        }
    }

    pub fn par_print_list<T: Send + Sync>(
        num_threads: usize,
        index: usize,
        list: &[Node<T>],
        print: impl Fn(&T) + Sync,
    ) {
        (0..num_threads)
            .into_par_iter()
            .for_each(|_| print_list(index, list, |n| print(n)));
    }
}

mod mutex {
    use rayon::prelude::*;
    use std::{mem, sync::Mutex};
    use typed_arena::Arena as TypedArena;

    pub struct Node<'arena, T> {
        data: T,
        next: Option<&'arena Mutex<Node<'arena, T>>>,
    }

    /// Create a linked list segment.
    pub fn init<'arena>(
        arena: &'arena mut TypedArena<Mutex<Node<'arena, u32>>>,
        list_size: u32,
    ) -> &'arena Mutex<Node<'arena, u32>> {
        let mut numbers = Node {
            data: 0,
            next: None,
        };

        for i in 1..list_size {
            numbers = Node {
                data: i,
                next: Some(arena.alloc(Mutex::new(numbers))),
            };
        }
        arena.alloc(Mutex::new(numbers))
    }

    /// Reverse the list.
    pub fn reverse<'arena, T>(
        mut list: &'arena Mutex<Node<'arena, T>>,
    ) -> Option<&'arena Mutex<Node<'arena, T>>> {
        let mut reversed = None;
        loop {
            let next = {
                let mut node = list.lock().unwrap();
                mem::replace(&mut node.next, reversed)
            };
            reversed = Some(list);
            if let Some(next) = next {
                list = next;
            } else {
                break;
            }
        }
        reversed
    }

    pub fn main(list_size: u32, print: impl Fn(&u32)) {
        let mut arena = TypedArena::with_capacity(list_size as usize);
        let list = init(&mut arena, list_size);
        print_list(Some(&*list), |n| print(n));
        let reversed = reverse(list);
        print_list(reversed, |n| print(n));
    }

    pub fn par_main(list_size: u32, print: impl Fn(&u32) + Sync) {
        let mut arena = TypedArena::with_capacity(list_size as usize);
        let list = init(&mut arena, list_size);
        rayon::join(
            || print_list(Some(&*list), |n| print(n)),
            || print_list(Some(&*list), |n| print(n)),
        );
        let reversed = reverse(list);
        print_list(reversed, |n| print(n));
    }

    pub fn print_list<'arena, T>(mut list: Option<&Mutex<Node<'arena, T>>>, print: impl Fn(&T)) {
        while let Some(node) = list {
            let node = node.lock().unwrap();
            print(&node.data);
            list = node.next;
        }
    }

    pub fn par_print_list<'arena, T: Send + Sync>(
        num_threads: usize,
        list: &Mutex<Node<'arena, T>>,
        print: impl Fn(&T) + Sync,
    ) {
        (0..num_threads)
            .into_par_iter()
            .for_each(|_| print_list(Some(list), |n| print(n)));
    }
}

mod rwlock {
    use rayon::prelude::*;
    use std::{mem, sync::RwLock};
    use typed_arena::Arena as TypedArena;

    pub struct Node<'arena, T> {
        data: T,
        next: Option<&'arena RwLock<Node<'arena, T>>>,
    }

    /// Create a linked list segment.
    pub fn init<'arena>(
        arena: &'arena mut TypedArena<RwLock<Node<'arena, u32>>>,
        list_size: u32,
    ) -> &'arena RwLock<Node<'arena, u32>> {
        let mut numbers = Node {
            data: 0,
            next: None,
        };

        for i in 1..list_size {
            numbers = Node {
                data: i,
                next: Some(arena.alloc(RwLock::new(numbers))),
            };
        }
        arena.alloc(RwLock::new(numbers))
    }

    /// Reverse the list.
    pub fn reverse<'arena, T>(
        mut list: &'arena RwLock<Node<'arena, T>>,
    ) -> Option<&'arena RwLock<Node<'arena, T>>> {
        let mut reversed = None;
        loop {
            let next = {
                let mut node = list.write().unwrap();
                mem::replace(&mut node.next, reversed)
            };
            reversed = Some(list);
            if let Some(next) = next {
                list = next;
            } else {
                break;
            }
        }
        reversed
    }

    pub fn main(list_size: u32, print: impl Fn(&u32)) {
        let mut arena = TypedArena::with_capacity(list_size as usize);
        let list = init(&mut arena, list_size);
        print_list(Some(&*list), |n| print(n));
        let reversed = reverse(list);
        print_list(reversed, |n| print(n));
    }

    pub fn par_main(list_size: u32, print: impl Fn(&u32) + Sync) {
        let mut arena = TypedArena::with_capacity(list_size as usize);
        let list = init(&mut arena, list_size);
        rayon::join(
            || print_list(Some(&*list), |n| print(n)),
            || print_list(Some(&*list), |n| print(n)),
        );
        let reversed = reverse(list);
        print_list(reversed, |n| print(n));
    }

    pub fn print_list<'arena, T>(mut list: Option<&RwLock<Node<'arena, T>>>, print: impl Fn(&T)) {
        while let Some(node) = list {
            let node = node.read().unwrap();
            print(&node.data);
            list = node.next;
        }
    }

    pub fn par_print_list<'arena, T: Send + Sync>(
        num_threads: usize,
        list: &RwLock<Node<'arena, T>>,
        print: impl Fn(&T) + Sync,
    ) {
        (0..num_threads)
            .into_par_iter()
            .for_each(|_| print_list(Some(list), |n| print(n)));
    }
}

mod atomic_cell {
    use crossbeam::atomic::AtomicCell;
    use rayon::prelude::*;
    use typed_arena::Arena as TypedArena;

    pub struct Node<'arena, T> {
        data: T,
        next: AtomicCell<Option<&'arena Node<'arena, T>>>,
    }

    /// Create a linked list segment.
    pub fn init<'arena>(
        arena: &'arena mut TypedArena<Node<'arena, u32>>,
        list_size: u32,
    ) -> &'arena Node<'arena, u32> {
        let mut numbers = Node {
            data: 0,
            next: AtomicCell::new(None),
        };

        for i in 1..list_size {
            numbers = Node {
                data: i,
                next: AtomicCell::new(Some(arena.alloc(numbers))),
            };
        }
        arena.alloc(numbers)
    }

    /// Reverse the list.
    pub fn reverse<'arena, T>(
        mut list: &'arena Node<'arena, T>,
    ) -> Option<&'arena Node<'arena, T>> {
        let mut reversed = None;
        loop {
            let next = {
                let next = list.next.load();
                list.next.store(reversed);
                next
                // list.next.swap(reversed)
            };
            reversed = Some(list);
            if let Some(next) = next {
                list = next;
            } else {
                break;
            }
        }
        reversed
    }

    pub fn main(list_size: u32, print: impl Fn(&u32)) {
        let mut arena = TypedArena::with_capacity(list_size as usize);
        let list = init(&mut arena, list_size);
        print_list(Some(&*list), |n| print(n));
        let reversed = reverse(list);
        print_list(reversed, |n| print(n));
    }

    pub fn par_main(list_size: u32, print: impl Fn(&u32) + Sync) {
        let mut arena = TypedArena::with_capacity(list_size as usize);
        let list = init(&mut arena, list_size);
        rayon::join(
            || print_list(Some(&*list), |n| print(n)),
            || print_list(Some(&*list), |n| print(n)),
        );
        let reversed = reverse(list);
        print_list(reversed, |n| print(n));
    }

    pub fn print_list<'arena, T>(mut list: Option<&Node<'arena, T>>, print: impl Fn(&T)) {
        while let Some(node) = list {
            print(&node.data);
            list = node.next.load();
        }
    }

    pub fn par_print_list<'arena, T: Send + Sync>(
        num_threads: usize,
        list: &Node<'arena, T>,
        print: impl Fn(&T) + Sync,
    ) {
        (0..num_threads)
            .into_par_iter()
            .for_each(|_| print_list(Some(list), |n| print(n)));
    }
}

mod refcell {
    use std::{cell::RefCell, mem, rc::Rc};

    pub struct Node<T> {
        data: T,
        next: Option<Rc<RefCell<Node<T>>>>,
    }

    /// Create a linked list segment.
    pub fn init(list_size: u32) -> Rc<RefCell<Node<u32>>> {
        let mut numbers = Node {
            data: 0,
            next: None,
        };

        for i in 1..list_size {
            numbers = Node {
                data: i,
                next: Some(Rc::new(RefCell::new(numbers))),
            };
        }
        Rc::new(RefCell::new(numbers))
    }

    /// Reverse the list.
    pub fn reverse<T>(mut list: Rc<RefCell<Node<T>>>) -> Option<Rc<RefCell<Node<T>>>> {
        let mut reversed = None;
        loop {
            let next = {
                let mut node = list.borrow_mut();
                mem::replace(&mut node.next, reversed)
            };
            reversed = Some(list);
            if let Some(next) = next {
                list = next;
            } else {
                break;
            }
        }
        reversed
    }

    pub fn main(list_size: u32, print: impl Fn(&u32)) {
        let list = init(list_size);
        print_list(Some(&*list), |n| print(n));
        let reversed = reverse(list);
        print_list(reversed.as_deref(), |n| print(n));
    }

    pub fn print_list<T>(list: Option<&RefCell<Node<T>>>, print: impl Fn(&T)) {
        let mut next = if let Some(node) = list {
            let node = node.borrow();
            print(&node.data);
            node.next.clone()
        } else {
            return;
        };
        while let Some(node) = next {
            let node = node.borrow();
            print(&node.data);
            next = node.next.clone();
        }
    }
}

mod boxlist {
    use std::{borrow::BorrowMut, fmt, mem};

    pub struct Node<T> {
        data: T,
        next: Option<Box<Node<T>>>,
    }

    /// Create a linked list segment.
    pub fn init(list_size: u32) -> Box<Node<u32>> {
        let mut numbers = Node {
            data: 0,
            next: None,
        };

        for i in 1..list_size {
            numbers = Node {
                data: i,
                next: Some(Box::new(numbers)),
            };
        }

        Box::new(numbers)
    }

    /// Reverse the list.
    pub fn reverse<T>(mut list: Box<Node<T>>) -> Option<Box<Node<T>>> {
        let mut reversed = None;
        loop {
            let next = {
                let node: &mut Node<_> = list.borrow_mut();
                mem::replace(&mut node.next, reversed)
            };
            reversed = Some(list);
            if let Some(next) = next {
                list = next;
            } else {
                break;
            }
        }
        reversed
    }

    pub fn print_list<T: fmt::Debug>(mut list: Option<&Node<T>>, print: impl Fn(&T)) {
        while let Some(node) = list {
            print(&node.data);
            list = node.next.as_deref();
        }
    }

    pub fn main(list_size: u32, print: impl Fn(&u32)) {
        let list = init(list_size);
        print_list(Some(&*list), |n| print(n));
        let reversed = reverse(list);
        print_list(reversed.as_deref(), |n| print(n));
    }
}

mod immut {
    use std::rc::Rc;

    pub struct Node<T> {
        data: T,
        next: Option<Rc<Node<T>>>,
    }

    /// Create a linked list segment.
    pub fn init(list_size: u32) -> Rc<Node<u32>> {
        let mut numbers = Node {
            data: 0,
            next: None,
        };

        for i in 1..list_size {
            numbers = Node {
                data: i,
                next: Some(Rc::new(numbers)),
            };
        }
        Rc::new(numbers)
    }

    pub fn print_list<T>(mut list: Option<&Node<T>>, print: impl Fn(&T)) {
        while let Some(node) = list {
            print(&node.data);
            list = node.next.as_deref();
        }
    }
}

fn bench_linked_list(c: &mut Criterion) {
    let list_size = 1000;
    let par_list_size = 1_000_000;
    c.bench_function("rayon overhead", |b| {
        b.iter(|| {
            arena::par_inner(|n| {
                black_box(n);
            })
        })
    });

    c.bench_function("linked list vec", |b| {
        b.iter(|| {
            vector::main(black_box(list_size), |n| {
                black_box(n);
            })
        })
    });
    c.bench_function("linked list vec (par)", |b| {
        b.iter(|| {
            vector::par_main(black_box(list_size), |n| {
                black_box(n);
            })
        })
    });
    c.bench_function("linked list vec init", |b| {
        b.iter(|| black_box(vector::init(black_box(list_size))))
    });
    c.bench_function("linked list vec reverse", |b| {
        let (mut list, mut index) = vector::init(list_size);
        b.iter(|| index = black_box(vector::reverse(index, &mut list)));
    });
    c.bench_function("linked list vec print", |b| {
        let (list, index) = vector::init(list_size);
        b.iter(|| {
            black_box(vector::print_list(index, &list, |n| {
                black_box(n);
            }))
        });
    });
    c.bench_function("linked list vec par_print (×2)", |b| {
        let (list, index) = vector::init(par_list_size);
        b.iter(|| {
            black_box(vector::par_print_list(2, index, &list, |n| {
                black_box(n);
            }))
        });
    });
    c.bench_function("linked list vec par_print (×4)", |b| {
        let (list, index) = vector::init(par_list_size);
        b.iter(|| {
            black_box(vector::par_print_list(4, index, &list, |n| {
                black_box(n);
            }))
        });
    });
    c.bench_function("linked list boxlist", |b| {
        b.iter(|| {
            boxlist::main(black_box(list_size), |n| {
                black_box(n);
            })
        })
    });
    c.bench_function("linked list boxlist init", |b| {
        b.iter(|| boxlist::init(black_box(list_size)))
    });
    c.bench_function("linked list boxlist print", |b| {
        let list = boxlist::init(list_size);
        b.iter(|| {
            black_box(boxlist::print_list(Some(&*list), |n| {
                black_box(n);
            }))
        });
    });

    c.bench_function("linked list arena atomic_cell", |b| {
        b.iter(|| {
            atomic_cell::main(black_box(list_size), |n| {
                black_box(n);
            })
        })
    });
    c.bench_function("linked list arena atomic_cell (par)", |b| {
        b.iter(|| {
            atomic_cell::par_main(black_box(list_size), |n| {
                black_box(n);
            })
        })
    });
    c.bench_function("linked list arena atomic_cell init", |b| {
        b.iter(|| {
            let mut arena = TypedArena::with_capacity(black_box(list_size as usize));
            black_box(atomic_cell::init(&mut arena, black_box(list_size)));
        })
    });
    c.bench_function("linked list arena atomic_cell reverse", |b| {
        let mut arena = TypedArena::with_capacity(list_size as usize);
        let mut list = atomic_cell::init(&mut arena, list_size);
        b.iter(|| list = black_box(atomic_cell::reverse(list)).unwrap());
    });
    c.bench_function("linked list arena atomic_cell print", |b| {
        let mut arena = TypedArena::with_capacity(list_size as usize);
        let list = atomic_cell::init(&mut arena, list_size);
        b.iter(|| {
            black_box(atomic_cell::print_list(Some(&*list), |n| {
                black_box(n);
            }))
        });
    });
    c.bench_function("linked list arena atomic_cell par_print (×2)", |b| {
        let mut arena = TypedArena::with_capacity(par_list_size as usize);
        let list = atomic_cell::init(&mut arena, par_list_size);
        b.iter(|| {
            black_box(atomic_cell::par_print_list(2, list, |n| {
                black_box(n);
            }))
        });
    });
    c.bench_function("linked list arena atomic_cell par_print (×4)", |b| {
        let mut arena = TypedArena::with_capacity(par_list_size as usize);
        let list = atomic_cell::init(&mut arena, par_list_size);
        b.iter(|| {
            black_box(atomic_cell::par_print_list(4, list, |n| {
                black_box(n);
            }))
        });
    });

    c.bench_function("linked list immut init", |b| {
        b.iter(|| immut::init(black_box(list_size)))
    });
    c.bench_function("linked list immut print", |b| {
        let list = immut::init(list_size);
        b.iter(|| {
            black_box(immut::print_list(Some(&*list), |n| {
                black_box(n);
            }))
        });
    });

    c.bench_function("linked list rc refcell", |b| {
        b.iter(|| {
            refcell::main(black_box(list_size), |n| {
                black_box(n);
            })
        })
    });
    c.bench_function("linked list rc refcell init", |b| {
        b.iter(|| refcell::init(black_box(list_size)))
    });
    c.bench_function("linked list rc refcell reverse", |b| {
        let mut list = refcell::init(list_size);
        b.iter(|| list = black_box(refcell::reverse(list.clone())).unwrap());
    });
    c.bench_function("linked list rc refcell print", |b| {
        let list = refcell::init(list_size);
        b.iter(|| {
            black_box(refcell::print_list(Some(&*list), |n| {
                black_box(n);
            }))
        });
    });

    c.bench_function("linked list rc ghostcell", |b| {
        b.iter(|| {
            ghost::main(black_box(list_size), |n| {
                black_box(n);
            })
        })
    });
    c.bench_function("linked list rc ghostcell init", |b| {
        b.iter(|| ghost::init(black_box(list_size)))
    });
    c.bench_function("linked list rc ghostcell reverse", |b| {
        ghostcell_examples::GhostToken::new(|mut token| {
            let mut list = ghost::init(list_size);
            b.iter(|| list = black_box(ghost::reverse(list.clone(), &mut token)).unwrap());
        });
    });
    c.bench_function("linked list rc ghostcell print", |b| {
        ghostcell_examples::GhostToken::new(|token| {
            let list = ghost::init(list_size);
            b.iter(|| {
                black_box(ghost::print_list(Some(&*list), &token, |n| {
                    black_box(n);
                }))
            });
        });
    });

    c.bench_function("linked list arc ghostcell", |b| {
        b.iter(|| {
            arc_ghost::main(black_box(list_size), |n| {
                black_box(n);
            })
        })
    });
    c.bench_function("linked list arc ghostcell (par)", |b| {
        b.iter(|| {
            arc_ghost::par_main(black_box(list_size), |n| {
                black_box(n);
            })
        })
    });
    c.bench_function("linked list arc ghostcell init", |b| {
        b.iter(|| {
            black_box(arc_ghost::init(black_box(list_size)));
        })
    });
    c.bench_function("linked list arc ghostcell reverse", |b| {
        ghostcell_examples::GhostToken::new(|mut token| {
            let mut list = arc_ghost::init(list_size);
            b.iter(|| list = black_box(arc_ghost::reverse(list.clone(), &mut token)).unwrap());
        });
    });
    c.bench_function("linked list arc ghostcell print", |b| {
        ghostcell_examples::GhostToken::new(|token| {
            let list = arc_ghost::init(list_size);
            b.iter(|| {
                black_box(arc_ghost::print_list(Some(&list), &token, |n| {
                    black_box(n);
                }))
            });
        });
    });
    c.bench_function("linked list arc ghostcell par_print (×2)", |b| {
        ghostcell_examples::GhostToken::new(|token| {
            let list = arc_ghost::init(par_list_size);
            b.iter(|| {
                black_box(arc_ghost::par_print_list(2, &list, &token, |n| {
                    black_box(n);
                }))
            });
        });
    });
    c.bench_function("linked list arc ghostcell par_print (×4)", |b| {
        ghostcell_examples::GhostToken::new(|token| {
            let list = arc_ghost::init(par_list_size);
            b.iter(|| {
                black_box(arc_ghost::par_print_list(4, &list, &token, |n| {
                    black_box(n);
                }))
            });
        });
    });

    c.bench_function("linked list arena cell", |b| {
        b.iter(|| {
            cell_arena::main(black_box(list_size), |n| {
                black_box(n);
            })
        })
    });
    c.bench_function("linked list arena cell init", |b| {
        b.iter(|| {
            let mut arena = TypedArena::with_capacity(black_box(list_size as usize));
            black_box(cell_arena::init(&mut arena, black_box(list_size)));
        })
    });
    c.bench_function("linked list arena cell reverse", |b| {
        let mut arena = TypedArena::with_capacity(list_size as usize);
        let mut list = cell_arena::init(&mut arena, list_size);
        b.iter(|| list = black_box(cell_arena::reverse(list)).unwrap());
    });
    c.bench_function("linked list arena cell print", |b| {
        let mut arena = TypedArena::with_capacity(list_size as usize);
        let list = cell_arena::init(&mut arena, list_size);
        b.iter(|| {
            black_box(cell_arena::print_list(Some(&*list), |n| {
                black_box(n);
            }))
        });
    });

    c.bench_function("linked list arena refcell", |b| {
        b.iter(|| {
            refcell_arena::main(black_box(list_size), |n| {
                black_box(n);
            })
        })
    });
    c.bench_function("linked list arena refcell init", |b| {
        b.iter(|| {
            let mut arena = TypedArena::with_capacity(black_box(list_size as usize));
            black_box(refcell_arena::init(&mut arena, black_box(list_size)));
        })
    });
    c.bench_function("linked list arena refcell reverse", |b| {
        let mut arena = TypedArena::with_capacity(list_size as usize);
        let mut list = refcell_arena::init(&mut arena, list_size);
        b.iter(|| list = black_box(refcell_arena::reverse(list)).unwrap());
    });
    c.bench_function("linked list arena refcell print", |b| {
        let mut arena = TypedArena::with_capacity(list_size as usize);
        let list = refcell_arena::init(&mut arena, list_size);
        b.iter(|| {
            black_box(refcell_arena::print_list(Some(&*list), |n| {
                black_box(n);
            }))
        });
    });

    c.bench_function("linked list arena ghostcell", |b| {
        b.iter(|| {
            arena::main(black_box(list_size), |n| {
                black_box(n);
            })
        })
    });
    c.bench_function("linked list arena ghostcell (par)", |b| {
        b.iter(|| {
            arena::par_main(black_box(list_size), |n| {
                black_box(n);
            })
        })
    });
    c.bench_function("linked list arena ghostcell init", |b| {
        b.iter(|| {
            let mut arena = TypedArena::with_capacity(black_box(list_size as usize));
            black_box(arena::init(&mut arena, black_box(list_size)));
        })
    });
    c.bench_function("linked list arena ghostcell reverse", |b| {
        ghostcell_examples::GhostToken::new(|mut token| {
            let mut arena = TypedArena::with_capacity(list_size as usize);
            let mut list = arena::init(&mut arena, list_size);
            b.iter(|| list = black_box(arena::reverse(list, &mut token)).unwrap());
        });
    });
    c.bench_function("linked list arena ghostcell print", |b| {
        ghostcell_examples::GhostToken::new(|token| {
            let mut arena = TypedArena::with_capacity(list_size as usize);
            let list = arena::init(&mut arena, list_size);
            b.iter(|| {
                black_box(arena::print_list(Some(&list), &token, |n| {
                    black_box(n);
                }))
            });
        });
    });
    c.bench_function("linked list arena ghostcell par_print (×2)", |b| {
        ghostcell_examples::GhostToken::new(|token| {
            let mut arena = TypedArena::with_capacity(par_list_size as usize);
            let list = arena::init(&mut arena, par_list_size);
            b.iter(|| {
                black_box(arena::par_print_list(2, &list, &token, |n| {
                    black_box(n);
                }))
            });
        });
    });
    c.bench_function("linked list arena ghostcell par_print (×4)", |b| {
        ghostcell_examples::GhostToken::new(|token| {
            let mut arena = TypedArena::with_capacity(par_list_size as usize);
            let list = arena::init(&mut arena, par_list_size);
            b.iter(|| {
                black_box(arena::par_print_list(4, &list, &token, |n| {
                    black_box(n);
                }))
            });
        });
    });

    c.bench_function("linked list rwlock arena ghostcell", |b| {
        b.iter(|| {
            rwlock_arena::main(black_box(list_size), |n| {
                black_box(n);
            })
        })
    });
    c.bench_function("linked list rwlock arena ghostcell (par)", |b| {
        b.iter(|| {
            rwlock_arena::par_main(black_box(list_size), |n| {
                black_box(n);
            })
        })
    });
    c.bench_function("linked list rwlock arena ghostcell init", |b| {
        b.iter(|| {
            let mut arena = TypedArena::with_capacity(black_box(list_size as usize));
            black_box(rwlock_arena::init(&mut arena, black_box(list_size)));
        })
    });
    c.bench_function("linked list rwlock arena ghostcell reverse", |b| {
        ghostcell_examples::GhostToken::new(|token| {
            let token = std::sync::RwLock::new(token);
            let mut arena = TypedArena::with_capacity(list_size as usize);
            let mut list = rwlock_arena::init(&mut arena, list_size);
            b.iter(|| list = black_box(rwlock_arena::reverse(list, &token)).unwrap());
        });
    });
    c.bench_function("linked list rwlock arena ghostcell print", |b| {
        ghostcell_examples::GhostToken::new(|token| {
            let token = std::sync::RwLock::new(token);
            let mut arena = TypedArena::with_capacity(list_size as usize);
            let list = rwlock_arena::init(&mut arena, list_size);
            b.iter(|| {
                black_box(rwlock_arena::print_list(Some(&list), &token, |n| {
                    black_box(n);
                }))
            });
        });
    });
    c.bench_function("linked list rwlock arena ghostcell par_print (×2)", |b| {
        ghostcell_examples::GhostToken::new(|token| {
            let token = std::sync::RwLock::new(token);
            let mut arena = TypedArena::with_capacity(par_list_size as usize);
            let list = rwlock_arena::init(&mut arena, par_list_size);
            b.iter(|| {
                black_box(rwlock_arena::par_print_list(2, &list, &token, |n| {
                    black_box(n);
                }))
            });
        });
    });
    c.bench_function("linked list rwlock arena ghostcell par_print (×4)", |b| {
        ghostcell_examples::GhostToken::new(|token| {
            let token = std::sync::RwLock::new(token);
            let mut arena = TypedArena::with_capacity(par_list_size as usize);
            let list = rwlock_arena::init(&mut arena, par_list_size);
            b.iter(|| {
                black_box(rwlock_arena::par_print_list(4, &list, &token, |n| {
                    black_box(n);
                }))
            });
        });
    });

    c.bench_function("linked list arc rwlock", |b| {
        b.iter(|| {
            arc_rwlock::main(black_box(list_size), |n| {
                black_box(n);
            })
        })
    });
    c.bench_function("linked list arc rwlock (par)", |b| {
        b.iter(|| {
            arc_rwlock::par_main(black_box(list_size), |n| {
                black_box(n);
            })
        })
    });
    c.bench_function("linked list arc rwlock init", |b| {
        b.iter(|| {
            black_box(arc_rwlock::init(black_box(list_size)));
        })
    });
    c.bench_function("linked list arc rwlock reverse", |b| {
        let mut list = arc_rwlock::init(list_size);
        b.iter(|| list = black_box(arc_rwlock::reverse(list.clone())).unwrap());
    });
    c.bench_function("linked list arc rwlock print", |b| {
        let list = arc_rwlock::init(list_size);
        b.iter(|| {
            black_box(arc_rwlock::print_list(Some(&*list), |n| {
                black_box(n);
            }))
        });
    });
    c.bench_function("linked list arc rwlock par_print (×2)", |b| {
        let list = arc_rwlock::init(par_list_size);
        b.iter(|| {
            black_box(arc_rwlock::par_print_list(2, &*list, |n| {
                black_box(n);
            }))
        });
    });
    c.bench_function("linked list arc rwlock par_print (×4)", |b| {
        let list = arc_rwlock::init(par_list_size);
        b.iter(|| {
            black_box(arc_rwlock::par_print_list(4, &*list, |n| {
                black_box(n);
            }))
        });
    });
    c.bench_function("linked list arc rwlock par_print (×8)", |b| {
        let list = arc_rwlock::init(par_list_size);
        b.iter(|| {
            black_box(arc_rwlock::par_print_list(8, &*list, |n| {
                black_box(n);
            }))
        });
    });

    c.bench_function("linked list arena mutex", |b| {
        b.iter(|| {
            mutex::main(black_box(list_size), |n| {
                black_box(n);
            })
        })
    });
    c.bench_function("linked list arena mutex (par)", |b| {
        b.iter(|| {
            mutex::par_main(black_box(list_size), |n| {
                black_box(n);
            })
        })
    });
    c.bench_function("linked list arena mutex init", |b| {
        b.iter(|| {
            let mut arena = TypedArena::with_capacity(black_box(list_size as usize));
            black_box(mutex::init(&mut arena, black_box(list_size)));
        })
    });
    c.bench_function("linked list arena mutex reverse", |b| {
        let mut arena = TypedArena::with_capacity(list_size as usize);
        let mut list = mutex::init(&mut arena, list_size);
        b.iter(|| list = black_box(mutex::reverse(list)).unwrap());
    });
    c.bench_function("linked list arena mutex print", |b| {
        let mut arena = TypedArena::with_capacity(list_size as usize);
        let list = mutex::init(&mut arena, list_size);
        b.iter(|| {
            black_box(mutex::print_list(Some(&*list), |n| {
                black_box(n);
            }))
        });
    });
    c.bench_function("linked list arena mutex par_print (×2)", |b| {
        let mut arena = TypedArena::with_capacity(par_list_size as usize);
        let list = mutex::init(&mut arena, par_list_size);
        b.iter(|| {
            black_box(mutex::par_print_list(2, list, |n| {
                black_box(n);
            }))
        });
    });
    c.bench_function("linked list arena mutex par_print (×4)", |b| {
        let mut arena = TypedArena::with_capacity(par_list_size as usize);
        let list = mutex::init(&mut arena, par_list_size);
        b.iter(|| {
            black_box(mutex::par_print_list(4, list, |n| {
                black_box(n);
            }))
        });
    });

    c.bench_function("linked list arena rwlock", |b| {
        b.iter(|| {
            rwlock::main(black_box(list_size), |n| {
                black_box(n);
            })
        })
    });
    c.bench_function("linked list arena rwlock (par)", |b| {
        b.iter(|| {
            rwlock::par_main(black_box(list_size), |n| {
                black_box(n);
            })
        })
    });
    c.bench_function("linked list arena rwlock init", |b| {
        b.iter(|| {
            let mut arena = TypedArena::with_capacity(black_box(list_size as usize));
            black_box(rwlock::init(&mut arena, black_box(list_size)));
        })
    });
    c.bench_function("linked list arena rwlock reverse", |b| {
        let mut arena = TypedArena::with_capacity(list_size as usize);
        let mut list = rwlock::init(&mut arena, list_size);
        b.iter(|| list = black_box(rwlock::reverse(list)).unwrap());
    });
    c.bench_function("linked list arena rwlock print", |b| {
        let mut arena = TypedArena::with_capacity(list_size as usize);
        let list = rwlock::init(&mut arena, list_size);
        b.iter(|| {
            black_box(rwlock::print_list(Some(&*list), |n| {
                black_box(n);
            }))
        });
    });
    c.bench_function("linked list arena rwlock par_print (×2)", |b| {
        let mut arena = TypedArena::with_capacity(par_list_size as usize);
        let list = rwlock::init(&mut arena, par_list_size);
        b.iter(|| {
            black_box(rwlock::par_print_list(2, list, |n| {
                black_box(n);
            }))
        });
    });
    c.bench_function("linked list arena rwlock par_print (×4)", |b| {
        let mut arena = TypedArena::with_capacity(par_list_size as usize);
        let list = rwlock::init(&mut arena, par_list_size);
        b.iter(|| {
            black_box(rwlock::par_print_list(4, list, |n| {
                black_box(n);
            }))
        });
    });
}

criterion_group!(benches, bench_linked_list);
criterion_main!(benches);
