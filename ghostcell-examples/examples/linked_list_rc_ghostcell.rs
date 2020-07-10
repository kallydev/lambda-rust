use ghostcell_examples::{GhostCell, GhostToken};
use std::{fmt, mem, rc::Rc};

struct Node<'id, T> {
    data: T,
    next: Option<Rc<GhostCell<'id, Node<'id, T>>>>,
}

pub fn main() {
    GhostToken::new(|mut token| {
        let mut numbers = Node {
            data: 0,
            next: None,
        };

        // Create a linked list segment.
        for i in 1..10 {
            numbers = Node {
                data: i,
                next: Some(Rc::new(GhostCell::new(numbers))),
            };
        }
        let mut list = Rc::new(GhostCell::new(numbers));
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
        print_list(reversed.as_deref(), &token);
    });
}

fn print_list<'a, 'id, T: fmt::Debug>(
    mut list: Option<&'a GhostCell<'id, Node<'id, T>>>,
    token: &'a GhostToken<'id>,
) {
    print!("[");
    while let Some(node) = list {
        let node = token.borrow(node);
        print!("{:?}, ", node.data);
        list = node.next.as_deref();
    }
    println!("]");
}
