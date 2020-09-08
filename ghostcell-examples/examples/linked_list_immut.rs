use std::{fmt, rc::Rc};

struct Node<T> {
    data: T,
    next: Option<Rc<Node<T>>>,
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
            next: Some(Rc::new(numbers)),
        };
    }
    let list = Rc::new(numbers);
    print!("Numbers: ");
    print_list(Some(&*list));
}

fn print_list<T: fmt::Debug>(mut list: Option<&Node<T>>) {
    print!("[");
    while let Some(node) = list {
        print!("{:?}, ", node.data);
        list = node.next.as_deref();
    }
    println!("]");
}
