use std::{borrow::BorrowMut, fmt, mem};

struct Node<T> {
    data: T,
    next: Option<Box<Node<T>>>,
}

pub fn main() {
    let mut numbers = Node {
        data: 0,
        next: None,
    };

    // Create a linked list segment.
    for i in 1..10 {
        numbers = Node {
            data: i,
            next: Some(Box::new(numbers)),
        };
    }
    let mut list = Box::new(numbers);
    print!("Numbers: ");
    print_list(Some(&*list));

    // Reverse the list.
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
    print!("Reverse: ");
    print_list(reversed.as_deref());
}

fn print_list<T: fmt::Debug>(mut list: Option<&Node<T>>) {
    print!("[");
    while let Some(node) = list {
        print!("{:?}, ", node.data);
        list = node.next.as_deref();
    }
    println!("]");
}
