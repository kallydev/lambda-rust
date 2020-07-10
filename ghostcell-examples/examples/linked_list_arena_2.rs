use std::{
    fmt,
    mem,
};
use typed_arena::Arena as TypedArena;
use ghostcell_examples::{GhostCell, GhostToken};

struct Node<'arena, 'id, T> {
    data: T,
    next: Option<&'arena GhostCell<'id, Node<'arena, 'id, T>>>,
}


fn reverse<'arena, 'id, T>(
  mut list: &'arena GhostCell<'id, Node<'arena, 'id, T>>,
  token: &mut GhostToken<'id>)
  -> &'arena GhostCell<'id, Node<'arena, 'id, T>> {
    let mut reversed : Option<&'arena GhostCell<'id, Node<'arena, 'id, T>>> = None;
    loop {
        let old_next : Option<&'arena GhostCell<'id, Node<'arena, 'id, T>>> = {
            let guard : &mut Node<'arena, 'id, T> = token.borrow_mut(&list);
            mem::replace(&mut guard.next, reversed)
        };
        reversed = Some(list);
        if let Some(old_next) = old_next {
            list = old_next;
        } else {
            return reversed.unwrap(); // We know the reversed list will end up nonempty.
        }
    }
}

fn fold_list<'arena, 'id, B, T>(
  list: &GhostCell<'id, Node<'arena, 'id, T>>,
  token: &GhostToken<'id>,
  mut acc: B, mut f: impl FnMut(B, &T) -> B) -> B
{
    let mut cur : Option<&GhostCell<'id, Node<'arena, 'id, T>>> = Some(list);
    while let Some(node) = cur {
        let guard : &Node<'arena, 'id,T> = token.borrow(node);
        acc = f(acc, &guard.data);
        cur = guard.next;
    }
    acc
}

fn do_list<'arena, 'id, T>(
  list: &GhostCell<'id, Node<'arena, 'id, T>>,
  token: &GhostToken<'id>, f: fn(&T)) {
    let mut cur : Option<&GhostCell<'id, Node<'arena, 'id, T>>> = Some(list);
    while let Some(node) = cur {
        let guard : &Node<'arena, 'id,T> = token.borrow(node); // immutably borrow `node` with `token`
        f(&guard.data);
        cur = guard.next;
    }
}

fn print_list<'arena, 'id, T: fmt::Debug>(
    list: &GhostCell<'id, Node<'arena, 'id, T>>,
    token: &GhostToken<'id>) {
    print!("[");
    do_list(list, token, |d|{ print!("{:?}, ", d) });
    print!("]");
}

fn init<'arena, 'id>(arena: &'arena TypedArena<Node<'arena, 'id, u32>>, list_size: u32)
  -> &'arena GhostCell<'id, Node<'arena, 'id, u32>>
{
    let mut numbers = Node { data: 0, next: None };

    for i in 1..list_size {
        numbers = Node {
            data: i,
            next: Some(GhostCell::from_mut(arena.alloc(numbers))),
        };
    }
    GhostCell::from_mut(arena.alloc(numbers))
}

fn main() {
    GhostToken::new(|mut token| {
        let list_size = 10;
        let arena = TypedArena::with_capacity(list_size as usize);
        // Create a linked list segment.
        let list = init(&arena, list_size);

        print!("Numbers: ");
        print_list(&list, &token);

        let sum = fold_list(list, &token, 0, |acc, n| acc + n);
        println!("Sum {:?}", sum);

        let reversed = reverse(list, &mut token);
        let len = fold_list(reversed, &token, 0, |acc, _| acc + 1);
        println!("Len {:?}", len);
    });
}
