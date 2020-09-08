use std::{cell::RefCell, fmt, mem, rc::Rc};

struct Node<T> {
    data: T,
    next: Option<Rc<RefCell<Node<T>>>>,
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
            next: Some(Rc::new(RefCell::new(numbers))),
        };
    }
    let mut list = Rc::new(RefCell::new(numbers));
    print!("Numbers: ");
    print_list(Some(&*list));

    // Reverse the list.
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

    print!("Reverse: ");
    print_list(reversed.as_deref());
}

fn print_list<T: fmt::Debug>(list: Option<&RefCell<Node<T>>>) {
    let mut next: Option<Rc<RefCell<Node<T>>>>;
    print!("[");
    next = if let Some(node) = list {
        let node = node.borrow();
        print!("{:?}, ", node.data);
        node.next.clone()
    } else {
        return;
    };
    while let Some(node) = next {
        let node = node.borrow();
        print!("{:?}, ", node.data);
        next = node.next.clone();
    }
    println!("]");
}
