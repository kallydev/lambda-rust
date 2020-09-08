use std::{
  fmt,
  sync::Arc,
  sync::RwLock,
  sync::RwLockWriteGuard,
  sync::RwLockReadGuard,
  mem,
  ops::Deref,
  ops::DerefMut,
};
use rayon;

/// The Arc<RwLock> Example from §3 and §4.3 of the paper.
/// Run from the `./ghostcell-examples` directory, with the command
/// `cargo run --example linked_list_arc_rwlock`.

struct Node<T> {
  data: T,
  next: Option<Arc<RwLock<Node<T>>>>
}
type NodePtr<T> = Arc<RwLock<Node<T>>>;

fn init(list_size: u32) -> NodePtr<u32> {
  let mut numbers = Node { data: 0, next: None };
  for i in 1..list_size {
    numbers = Node {
      data: i,
      next: Some(Arc::new(RwLock::new(numbers))),
    };
  }
  Arc::new(RwLock::new(numbers))
}

// List cons (not consuming the tail).
fn cons<T>(head: T, tail: &NodePtr<T>) -> NodePtr<T> {
  Arc::new(RwLock::new(Node { data: head, next: Some(Arc::clone(tail)) }))
}

fn reverse<T>(mut list: NodePtr<T>) -> NodePtr<T> {
  let mut reversed : Option<NodePtr<T>> = None;
  loop {
    let old_next : Option<NodePtr<T>> = {
        // tie the mutable borrow of the current node to `guard`
        let mut guard : RwLockWriteGuard<Node<T>> = list.deref().write().unwrap();
        mem::replace(&mut guard.deref_mut().next, reversed)
    }; // the mutable borrow ends here as `guard` goes out of scope
    reversed = Some(list);
    if let Some(old_next) = old_next {
        list = old_next;
    } else {
        return reversed.unwrap(); // We know the reversed list will end up nonempty.
    }
  }
}

fn iterate<B, T>(list: &NodePtr<T>, mut acc: B, f: fn(B, &T) -> B) -> B {
  let mut cur : Option<NodePtr<T>> = Some(list.clone());
  while let Some(node) = cur {
      let guard : RwLockReadGuard<Node<T>> = node.deref().read().unwrap();
      acc = f(acc, &guard.deref().data);
      cur = guard.deref().next.clone();
  }
  acc
}

fn print_list<T: fmt::Debug>(list: &NodePtr<T>) {
    print!("[");
    iterate(list, 0, |acc, d|{ print!("{:?}, ", d) ; acc });
    print!("]");
}

fn full_par_rwlock(list_size: u32) {
  let list : Arc<RwLock<Node<u32>>> = init(list_size);
  let (sum, len) = rayon::join(
          || iterate(&list, 0, |acc, x| acc + x),
          || iterate(&list, 0, |acc, _| acc + 1)
      );
  let reversed = reverse(list);
  println!("Sum: {:}, Len: {:}", sum, len);
  print_list(&reversed);
}

pub fn main() {
  full_par_rwlock(10);
}
