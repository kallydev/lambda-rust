use ghostcell_examples::{GhostCell, GhostToken};
use std::{fmt, mem};
use typed_arena::Arena as TypedArena;

#[derive(Clone, Copy)]
struct Node<'arena, 'id, T> {
    data: T,
    next: Option<&'arena GhostCell<'id, Node<'arena, 'id, T>>>,
}

pub fn main() {
    GhostToken::new(|mut token| {
        //let mut arena = Arena::with_capacity(10 * mem::size_of::<Node<u32>>());
        // let mut arena = arena.allocator();
        let arena = TypedArena::with_capacity(10);
        let mut numbers = Node {
            data: 1,
            next: None,
        };

        // Create a linked list segment.
        for i in 2..11 {
            numbers = Node {
                data: i,
                next: Some(GhostCell::from_mut(arena.alloc(numbers))),
            };
        }
        let mut list = &GhostCell::new(numbers);
        print!("Numbers: ");
        print_list(Some(&*list), &token);

        let (sum, len) = rayon::join(
            || fold_list(Some(&*list), &token, 0, |acc, x| acc + x),
            || fold_list(Some(&*list), &token, 0, |acc, _| acc + 1),
        );
        println!("Sum: {:?}, Product: {:?}", sum, len);

        // Reverse the list.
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

        print!("Reverse: ");
        print_list(reversed, &token);
    });
}

fn fold_list<'arena, 'id, T, B>(
    mut list: Option<&GhostCell<'id, Node<'arena, 'id, T>>>,
    token: &GhostToken<'id>,
    init: B,
    mut reduce: impl FnMut(B, &T) -> B,
) -> B {
    let mut acc = init;
    while let Some(node) = list {
        let node = token.borrow(node);
        acc = reduce(acc, &node.data);
        list = node.next;
    }
    acc
}

fn print_list<'arena, 'id, T: fmt::Debug>(
    mut list: Option<&GhostCell<'id, Node<'arena, 'id, T>>>,
    token: &GhostToken<'id>,
) {
    print!("[");
    while let Some(node) = list {
        let node = token.borrow(node);
        print!("{:?}, ", node.data);
        list = node.next;
    }
    println!("]");
}
