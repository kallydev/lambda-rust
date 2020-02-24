use criterion::{black_box, criterion_group, criterion_main, Criterion};
use typed_arena::Arena as TypedArena;

mod ghost {
    use ghostcell_examples::{GhostCell, GhostSet};
    use std::{
        mem,
        rc::Rc,
    };

    pub struct Node<'id, T> {
        data: T,
        next: Option<Rc<GhostCell<'id, Node<'id, T>>>>,
    }

    /// Create a linked list segment.
    pub fn init<'id>(list_size: u32) -> Rc<GhostCell<'id, Node<'id, u32>>> {
        let mut numbers = Node { data: 0, next: None };

        for i in 1..list_size {
            numbers = Node {
                data: i,
                next: Some(Rc::new(GhostCell::new(numbers))),
            };
        }
        Rc::new(GhostCell::new(numbers))
    }

    /// Reverse the list.
    pub fn reverse<'id, T>(mut list: Rc<GhostCell<'id, Node<'id, T>>>, set: &mut GhostSet<'id>) -> Option<Rc<GhostCell<'id, Node<'id, T>>>> {
        let mut reversed = None;
        loop {
            let next = {
                let node = set.get_mut(&list);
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
        GhostSet::new(|mut set| {
            let list = init(list_size);
            print_list(Some(&*list), &set, |n| print(n));
            let reversed = reverse(list, &mut set);
            print_list(reversed.as_deref(), &set, |n| print(n));
        });
    }

    pub fn print_list<'a, 'id, T>(mut list: Option<&'a GhostCell<'id, Node<'id, T>>>, set: &'a GhostSet<'id>, print: impl Fn(&T)) {
        while let Some(node) = list {
            let node = set.get(&node);
            print(&node.data);
            list = node.next.as_deref();
        }
    }
}

mod arena {
    use ghostcell_examples::{GhostCell, GhostSet};
    use std::{
        mem,
    };
    use typed_arena::Arena as TypedArena;

    pub struct Node<'arena, 'id, T> {
        data: T,
        next: Option<&'arena GhostCell<'id, Node<'arena, 'id, T>>>,
    }

    /// Create a linked list segment.
    pub fn init<'arena, 'id>(arena: &'arena mut TypedArena<Node<'arena, 'id, u32>>, list_size: u32) -> &'arena GhostCell<'id, Node<'arena, 'id, u32>> {
        let mut numbers = Node { data: 0, next: None };

        for i in 1..list_size {
            numbers = Node {
                data: i,
                next: Some(GhostCell::from_mut(arena.alloc(numbers))),
            };
        }
        GhostCell::from_mut(arena.alloc(numbers))
    }

    /// Reverse the list.
    pub fn reverse<'arena, 'id, T>(mut list: &'arena GhostCell<'id, Node<'arena, 'id, T>>, set: &mut GhostSet<'id>) -> Option<&'arena GhostCell<'id, Node<'arena, 'id, T>>> {
        let mut reversed = None;
        loop {
            let next = {
                let node = set.get_mut(&list);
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
        GhostSet::new(|mut set| {
            let mut arena = TypedArena::with_capacity(list_size as usize);
            let list = init(&mut arena, list_size);
            print_list(Some(&*list), &set, |n| print(n));
            let reversed = reverse(list, &mut set);
            print_list(reversed, &set, |n| print(n));
        });
    }

    pub fn print_list<'arena, 'id, T>(mut list: Option<&GhostCell<'id, Node<'arena, 'id, T>>>, set: &GhostSet<'id>, print: impl Fn(&T)) {
        while let Some(node) = list {
            let node = set.get(&node);
            print(&node.data);
            list = node.next;
        }
    }
}

mod refcell {
    use std::{
        cell::RefCell,
        mem,
        rc::Rc,
    };

    pub struct Node<T> {
        data: T,
        next: Option<Rc<RefCell<Node<T>>>>,
    }

    /// Create a linked list segment.
    pub fn init(list_size: u32) -> Rc<RefCell<Node<u32>>> {
        let mut numbers = Node { data: 0, next: None };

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
            return
        };
        while let Some(node) = next {
            let node = node.borrow();
            print(&node.data);
            next = node.next.clone();
        }
    }
}

mod boxlist {
    use std::{
        fmt,
        mem,
        borrow::BorrowMut
    };

    pub struct Node<T> {
        data: T,
        next: Option<Box<Node<T>>>,
    }

    /// Create a linked list segment.
    pub fn init(list_size: u32) -> Box<Node<u32>> {
        let mut numbers = Node { data: 0, next: None };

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
                let node : &mut Node<_> = list.borrow_mut();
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
    use std::{
        rc::Rc,
    };

    pub struct Node<T> {
        data: T,
        next: Option<Rc<Node<T>>>,
    }

    /// Create a linked list segment.
    pub fn init(list_size: u32) -> Rc<Node<u32>> {
        let mut numbers = Node { data: 0, next: None };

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
    c.bench_function("linked list boxlist", |b| b.iter(|| boxlist::main(black_box(list_size), |n| { black_box(n); } )));
    c.bench_function("linked list boxlist init", |b| b.iter(|| boxlist::init(black_box(list_size))));
    c.bench_function("linked list boxlist print", |b| {
        let list = boxlist::init(list_size);
        b.iter(|| black_box(boxlist::print_list(Some(&*list), |n| { black_box(n); })));
    });

    c.bench_function("linked list immut init", |b| b.iter(|| immut::init(black_box(list_size))));
    c.bench_function("linked list immut print", |b| {
        let list = immut::init(list_size);
        b.iter(|| black_box(immut::print_list(Some(&*list), |n| { black_box(n); })));
    });

    c.bench_function("linked list refcell", |b| b.iter(|| refcell::main(black_box(list_size), |n| { black_box(n); } )));
    c.bench_function("linked list refcell init", |b| b.iter(|| refcell::init(black_box(list_size))));
    c.bench_function("linked list refcell reverse", |b| {
        let mut list = refcell::init(list_size);
        b.iter(|| list = black_box(refcell::reverse(list.clone())).unwrap());
    });
    c.bench_function("linked list refcell print", |b| {
        let list = refcell::init(list_size);
        b.iter(|| black_box(refcell::print_list(Some(&*list), |n| { black_box(n); })));
    });

    c.bench_function("linked list ghostcell", |b| b.iter(|| ghost::main(black_box(list_size), |n| { black_box(n); } )));
    c.bench_function("linked list ghostcell init", |b| b.iter(|| ghost::init(black_box(list_size))));
    c.bench_function("linked list ghostcell reverse", |b| {
        ghostcell_examples::GhostSet::new(|mut set| {
            let mut list = ghost::init(list_size);
            b.iter(|| list = black_box(ghost::reverse(list.clone(), &mut set)).unwrap());
        });
    });
    c.bench_function("linked list ghostcell print", |b| {
        ghostcell_examples::GhostSet::new(|set| {
            let list = ghost::init(list_size);
            b.iter(|| black_box(ghost::print_list(Some(&*list), &set, |n| { black_box(n); })));
        });
    });

    c.bench_function("linked list arena ghostcell", |b| b.iter(|| arena::main(black_box(list_size), |n| { black_box(n); } )));
    c.bench_function("linked list arena ghostcell init", |b| b.iter(|| {
        let mut arena = TypedArena::with_capacity(black_box(list_size as usize));
        black_box(arena::init(&mut arena, black_box(list_size)));
    }));
    c.bench_function("linked list arena ghostcell reverse", |b| {
        ghostcell_examples::GhostSet::new(|mut set| {
            let mut arena = TypedArena::with_capacity(list_size as usize);
            let mut list = arena::init(&mut arena, list_size);
            b.iter(|| list = black_box(arena::reverse(list.clone(), &mut set)).unwrap());
        });
    });
    c.bench_function("linked list arena ghostcell print", |b| {
        ghostcell_examples::GhostSet::new(|set| {
            let mut arena = TypedArena::with_capacity(list_size as usize);
            let list = arena::init(&mut arena, list_size);
            b.iter(|| black_box(arena::print_list(Some(&*list), &set, |n| { black_box(n); })));
        });
    });
}

criterion_group!(benches, bench_linked_list);
criterion_main!(benches);
