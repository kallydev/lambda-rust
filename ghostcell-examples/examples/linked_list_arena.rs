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
        // let mut arena = Arena::with_capacity(10 * mem::size_of::<Node<u32>>());
        // let mut arena = arena.allocator();
        let arena = TypedArena::with_capacity(10);
        let mut numbers = Node {
            data: 0,
            next: None,
        };

        // Create a linked list segment.
        for i in 1..10 {
            numbers = Node {
                data: i,
                next: Some(GhostCell::from_mut(arena.alloc(numbers))),
            };
        }
        let mut list = &GhostCell::new(numbers);
        print!("Numbers: ");
        print_list(Some(&*list), &token);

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
