use ghostcell_examples::{GhostCell, GhostToken};
use std::{
    fmt,
    sync::Arc,
    sync::RwLock,
    mem,
    ops::Deref,
    ops::DerefMut,
};
use rayon;

/// The Arc<GhostCell> Example from §4 of the paper.
/// Run from the `./ghostcell-examples` directory, with the command
/// `cargo run --example linked_list_arc_ghostcell`.

struct Node<'id, T> {
    data: T,
    next: Option<Arc<GhostCell<'id, Node<'id, T>>>>,
}
type NodePtr<'id, T> = Arc<GhostCell<'id, Node<'id, T>>>;

fn reverse<'id, T>(mut list: NodePtr<'id, T>, token: &mut GhostToken<'id>)
  -> NodePtr<'id, T> {
    let mut reversed : Option<NodePtr<'id, T>> = None;
    loop {
        let inner : &mut Node<'id, T> = token.borrow_mut(list.deref());
        let old_next : Option<NodePtr<'id, T>> =
            mem::replace(&mut inner.next, reversed);
        reversed = Some(list);
        if let Some(old_next) = old_next {
            list = old_next;
        } else {
            return reversed.unwrap(); // We know the reversed list will end up nonempty.
        }
    }
}

fn iterate<'id, B, T>(list: &NodePtr<'id, T>, token: &GhostToken<'id>,
                      mut acc: B, f: fn(B, &T) -> B) -> B {
    let mut cur : Option<&GhostCell<'id, Node<'id, T>>> = Some(&*list);
    while let Some(node) = cur {
        let inner : &Node<'id, T> = token.borrow(node); // immutably borrow `node` with `token`
        acc = f(acc, &inner.data);
        cur = inner.next.as_deref();
    }
    acc
}

fn init<'id>(list_size: u32) -> Arc<GhostCell<'id, Node<'id, u32>>> {
  let mut numbers = Node { data: 0, next: None };
  for i in 1..list_size {
    numbers = Node {
      data: i,
      next: Some(Arc::new(GhostCell::new(numbers))),
    };
  }
  Arc::new(GhostCell::new(numbers))
}

fn cons<'id, T>(head: T, tail: &NodePtr<'id, T>) -> NodePtr<'id, T> {
  Arc::new(GhostCell::new(Node { data: head, next: Some(Arc::clone(tail)) }))
}

fn print_list<'id, T: fmt::Debug>(list: &NodePtr<'id, T>, token: &GhostToken<'id>) {
    print!("[");
    iterate(list, token, 0, |acc, d|{ print!("{:?}, ", d) ; acc });
    print!("]");
}

fn full_par_ghostcell(list_size: u32) {
  GhostToken::new(|mut token| {
    let list : Arc<GhostCell<Node<u32>>> = init(list_size);
    let (sum, len) = rayon::join(
        || iterate(&list, &token, 0, |acc, x| acc + x),
        || iterate(&list, &token, 0, |acc, _| acc + 1)
    );
    let reversed = reverse(list, &mut token);
    println!("Sum: {:}, Len: {:}", sum, len);
    print_list(&reversed, &token);
  });
}

fn full_rwlock_ghost_token(list_size: u32) {
  GhostToken::new(|token| {
    let wlist : Arc<GhostCell<Node<u32>>> = init(list_size);
    let rlist = wlist.clone();
    let lock = RwLock::new(token);
    let _ = rayon::join(
        || {
            let mut guard = lock.write().unwrap();
            let reversed = reverse(wlist, guard.deref_mut());
            print_list(&reversed, guard.deref());
        },
        || {
            let guard = lock.read().unwrap();
            let sum = iterate(&rlist, guard.deref(), 0, |acc, x| acc + x);
            println!("Sum: {:}", sum);
        }
    );
  });
}

pub fn main() {
  full_par_ghostcell(10);
  full_rwlock_ghost_token(10);
}
