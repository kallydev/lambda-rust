use ghostcell_examples::{GhostCell, GhostSet};
use std::{
    fmt,
    rc::Rc,
    mem,
};

#[derive(Default)]
struct Node<'prev, 'next, T> {
    data: T,
    prev: GhostCell<'prev, Option<Rc<Node<'prev, 'next, T>>>>,
    next: GhostCell<'next, Option<Rc<Node<'prev, 'next, T>>>>,
}

impl<'prev, 'next, T> Drop for Node<'prev, 'next, T> {
    fn drop(&mut self) {
        let _ = self.prev.take();
    }
}

impl<'prev, 'next, T> Node<'prev, 'next, T> {
    pubb fn new(data: T) -> Self {
        Self {
            data,
            prev: GhostCell::new(None),
            next: GhostCell::new(None),
        }
    }
/*}


struct List<'prev, 'next, T> {
    first: Option<Rc<Node<'prev, 'next, T>>>,
    last: Option<Rc<Node<'prev, 'next, T>>>,
}

impl<'prev, 'next, T> Default for List<'prev, 'next, T> {
    fn default() -> self {
        Self {
            first: None,
            last: None,
        }
    }
}

impl<'prev, 'next, T> List<'prev, 'next, T> {*/
    pub fn push(self: Self, other: Self, prev_set: &mut GhostSet<'prev>, next_set: &mut GhostSet<'next>) {
        let self_next = {
            let self_next = mem::replace(next_set.get_mut(self).as_mut(), )
            let self_next_prev = self_next.and_then(|self_next| prev_set.get_mut(self_next).take());

        }
        let other_prev = prev_set.get_mut(&other.prev);
        let 
        let self_next = next_set.get_mut(self);
    }
}

pub fn main() {
    GhostSet::new(|mut set| {
        let mut numbers = Node { data: 0, next: None, prev: None };

        // Create a linked list segment.
        for i in 1..10 {
            numbers = Node {
                data: i,
                next: Some(Rc::new(GhostCell::new(numbers))),
            };
        }
        let mut list = Rc::new(GhostCell::new(numbers));
        print!("Numbers: ");
        print_list(Some(&*list), &set);

        // Reverse the list.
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

        print!("Reverse: ");
        print_list(reversed.as_deref(), &set);
    });
}

fn print_list<'a, 'id, T: fmt::Debug>(mut list: Option<&'a GhostCell<'id, Node<'id, T>>>, set: &'a GhostSet<'id>) {
    print!("[");
    while let Some(node) = list {
        let node = set.get(node);
        print!("{:?}, ", node.data);
        list = node.next.as_deref();
    }
    println!("]");
}
