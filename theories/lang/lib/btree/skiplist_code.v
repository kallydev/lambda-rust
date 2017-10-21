From iris.program_logic Require Export weakestpre.
From iris.base_logic.lib Require Import invariants fractional cancelable_invariants auth own namespaces.
From iris.proofmode Require Import tactics notation.
From lrust.lang Require Import lang proofmode lifting notation tactics.
From lrust.lang.lib Require Import new_delete.
From iris.algebra Require Import gset gmap list auth excl frac agree.
From stdpp Require Import list hlist (*listset*) sorting.
From lrust.lang.lib.btree Require Import atomic btree history.
Set Default Proof Using "Type".
Import uPred.

Section skiplist.
  Context (null: loc).

   Definition cas_next :=
    (λ: [ "x"; "cmp"; "val"],
     CAS ("x" +ₗ #2) "cmp" "val"
    )%V.

  Definition cas_value :=
    (λ: [ "x"; "cmp"; "val"],
     CAS ("x" +ₗ #1) "cmp" "val"
    )%V.

  Definition cas_head :=
    (λ: [ "x"; "cmp"; "val"],
     CAS ("x" +ₗ #0) "cmp" "val"
    )%V.

  Definition cas_right :=
    (λ: [ "x"; "cmp"; "val"],
     CAS ("x" +ₗ #2) "cmp" "val"
    )%V.

  Definition make_node :=
    (λ: [ "k"; "v"; "n" ],
     let: "x" := new [ #(3)%nat ] in
     "x" +ₗ #0 <- "k";;
     "x" +ₗ #1 <- "v";;
     "x" +ₗ #2 <- "n";;
     "x"
    )%V.

  Definition make_index :=
    (λ: [ "p"; "d"; "n" ],
     let: "x" := new [ #(3)%nat ] in
     "x" +ₗ #0 <- "p";;
     "x" +ₗ #1 <- "d";;
     "x" +ₗ #2 <- "n";;
     "x"
    )%V.

  Definition make_head :=
    (λ: [ "l"; "p"; "d"; "n" ],
     let: "x" := new [ #(3)%nat ] in
     "x" +ₗ #0 <- "p";;
     "x" +ₗ #1 <- "d";;
     "x" +ₗ #2 <- "n";;
     "x" +ₗ #3 <- "l";;
     "x"
    )%V.

  Definition make_marker :=
    (λ: [ "n" ],
     let: "x" := new [ #(3)%nat ] in
     "x" +ₗ #0 <- #1;;
     "x" +ₗ #1 <- "x";;
     "x" +ₗ #2 <- "n";;
     "x"
    )%V.

  Definition append_marker :=
    (λ: [ "x"; "next" ],
     cas_next [ "x"; "next"; make_marker [ "next" ] ]
    )%V.

  Definition link :=
    (λ: [ "x"; "cmp"; "val" ],
     "val" +ₗ #2 <-ˢᶜ "cmp";;
     if: !ˢᶜ ((!ˢᶜ ("x" +ₗ #0)) +ₗ #1) = #null then #false
     else cas_right [ "x"; "cmp"; "val" ]
    )%V.

  Definition unlink :=
    (λ: [ "x"; "cmp" ],
     if: !ˢᶜ ((!ˢᶜ ("x" +ₗ #0)) +ₗ #1) = #null
     then cas_right [ "x"; "cmp"; !ˢᶜ ("cmp" +ₗ #1) ]
     else #false
    )%V.

  Definition is_marker' :=
    (λ: ["x"],
     !ˢᶜ ("x" +ₗ #1) = "x"
    )%V.

  Definition compare :=
    (rec: "compare" [ "x";"y"] :=
       if: "x" ≤ "y" then
         if: "x" = "y" then #0
         else #-1
       else #1
    )%V.

  Definition help_delete :=
    (rec: "help_delete" [ "b";"n";"f" ] :=
       if: "f" = !ˢᶜ ("n" +ₗ #2) then
         if: "n" = !ˢᶜ ("b" +ₗ #2) then
           (if: "f" = #null then cas_next [ "n"; "f"; make_marker [ "f" ] ]
           else if: is_marker' [ "f" ] then cas_next [ "b"; "n"; !ˢᶜ ("f" +ₗ #2) ]
           else cas_next [ "n"; "f"; make_marker [ "f" ]]);; #()
         else #()
       else #()
    )%V.

  Definition try_reduce_level :=
    (rec: "try_reduce_level" [ "x" ] :=
     let: "h" := !ˢᶜ ("x" +ₗ #0) in
     if: #4 ≤ !ˢᶜ ("h" +ₗ #3) then
       let: "d" := !ˢᶜ ("h" +ₗ #1) in
       if: "d" = #null then #()
       else
         let: "e" := !ˢᶜ ("d" +ₗ #1) in
         if: "e" = #null then #()
         else if: !ˢᶜ ("e" +ₗ #2) = #null then #()
         else if: !ˢᶜ ("d" +ₗ #2) = #null then #()
         else if: !ˢᶜ ("h" +ₗ #2) = #null then #()
         else
           if: cas_head [ "x"; "h"; "d" ] then
             if: !ˢᶜ ("h" +ₗ #2) = #null then #()
             else (cas_head [ "x"; "d"; "h" ];; #())
           else #()
     else #()
    )%V.

  Definition find_predecessor_3 :=
    (λ: [ "x"; "k"; "inner";
          "find_predecessor"; "q"; "r";
          "find_predecessor_2"; "continue" ],
       if: "inner" then
         if: "continue" then
           let: "d" := !ˢᶜ ("q" +ₗ #1) in
           if: "d" = #null then
             !ˢᶜ ("q" +ₗ #0)
           else
             "find_predecessor_2" [ "x"; "k"; "inner"; "find_predecessor"; "d"; !ˢᶜ ("d" +ₗ #2) ]
         else "find_predecessor_2" [ "x"; "k"; "inner"; "find_predecessor"; "q"; "r" ]
       else "find_predecessor_2" [ "x"; "k"; "inner"; "find_predecessor"; "q"; "r" ]
    )%V.

  Definition find_predecessor_2 :=
    (rec: "find_predecessor_2" [ "x"; "k"; "inner"; "find_predecessor"; "q"; "r" ] :=
       if: "inner" then
         let: "continue" := #true in
         (if: "r" = #null then find_predecessor_3 [ "x"; "k"; "inner"; "find_predecessor"; "q"; "r"; "find_predecessor_2"; "continue" ]
          else
            let: "n" := !ˢᶜ ("r" +ₗ #0) in
            let: "tk" := !ˢᶜ ("n" +ₗ #0) in
            let: "tv" := !ˢᶜ ("n" +ₗ #1) in
            if: "tv" = #null then
              if: unlink [ "q"; "r" ] then
                find_predecessor_3 [ "x"; "k"; "inner"; "find_predecessor"; "q"; !ˢᶜ ("q" +ₗ #2); "find_predecessor_2"; #false ]
              else
                find_predecessor_3 [ "x"; "k"; #false; "find_predecessor"; "q"; "r"; "find_predecessor_2"; "continue" ]
            else if: #1 ≤ compare [ "k"; "tk" ] then
             find_predecessor_3 [ "x"; "k"; "inner"; "find_predecessor"; "r"; !ˢᶜ ("q" +ₗ #2); "find_predecessor_2"; #false ]
            else find_predecessor_3 [ "x"; "k"; "inner"; "find_predecessor"; "q"; "r"; "find_predecessor_2"; "continue" ]
         )
       else "find_predecessor" [ "x"; "k" ]
    )%V.
  
  Definition find_predecessor :=
    (rec: "find_predecessor" [ "x"; "k" ] :=
       let: "q" := !ˢᶜ ("x" +ₗ #0) in
       (find_predecessor_2 [ "x"; "k"; #true;
                             "find_predecessor";
                             "q"; !ˢᶜ ("q" +ₗ #2) ])
    )%V.

  Definition find_node :=
    (λ: [ "x"; "k" ],
     (rec: "find_node" [] :=
        let: "b" := find_predecessor [ "x"; "k" ] in
        (rec: "find_node_1" [ "b"; "n" ] :=
           if: "n" = #null then
             #null
           else
             let: "f" := !ˢᶜ ("n" +ₗ #2) in
             if: "n" = !ˢᶜ ("b" +ₗ #2) then
               let: "v" := !ˢᶜ ("n" +ₗ #1) in
               if: "v" = #null then (* n is deleted *)
                 help_delete [ "b"; "n"; "f" ];;
                 "find_node" []
               else if: "v" = "n" then (* b is deleted *)
                 "find_node" []
               else if: !ˢᶜ ("b" +ₗ #1) = #null then (* b is deleted *)
                 "find_node" []
               else
                 let: "c" := compare [ "k"; !ˢᶜ ("n" +ₗ #0) ] in
                 if: "c" = #0 then
                   Var "n"
                 else if: "c" ≤ #-1 then
                   #null
                 else
                   "find_node_1" [ "n"; "f" ]
             else
               "find_node" [] (* inconsistent read *)
        ) [ "b"; !ˢᶜ ("b" +ₗ #2) ]
     ) []
    )%V.

  Definition build_index_chain_1 :=
    (λ: [ "z"; "level" ],
     (rec: "build_index_chain_1" [ "i"; "idx" ] :=
        if: "i" ≤ "level"
        then "build_index_chain_1" [ "i" + #1; make_index [ "z"; "idx"; #null ] ]
        else Var "idx") [ #1; #null ]
    )%V.

  Definition build_index_chain_2 :=
    (λ: [ "z"; "level"; "idxs" ],
     (rec: "build_index_chain_2" [ "i"; "idx" ] :=
        if: "i" ≤ "level" then
          "idxs" +ₗ "i" <- "idx" ;;
          "build_index_chain_2" [ "i" + #1; make_index [ "z"; "idx"; #null ] ]
        else Var "idx") [ #1; #null ]
    )%V.

  Definition build_index_chain_3 :=
    (λ: [ "h"; "oldlevel"; "level"; "idxs" ],
     let: "oldbase" := !ˢᶜ ("h" +ₗ #0) in 
     (rec: "build_index_chain_3" [ "j"; "newh" ] :=
        if: "j" ≤ "level" then
          "build_index_chain_3" [ "j" + #1;
                                  make_head [ "oldbase"; "newh"; !("idxs" +ₗ "j"); "j" ] ]
        else Var "newh") [ "oldlevel" + #1; "h" ]
    )%V.

  Definition build_index_chain_4 :=
    (λ: [ "x"; "h"; "idx"; "level"; "idxs" ],
     (rec: "build_index_chain_4" [] :=
        "h" <- !ˢᶜ ("x" +ₗ #0);;
        let: "old_level" := !ˢᶜ ("h" +ₗ #3) in
        if: "level" ≤ "old_level" then
          Var "idx"
        else
          let: "newh" := build_index_chain_3
                           [ "h"; "old_level"; "level"; "idxs" ] in
          if: cas_head [ "x"; "h"; "newh" ] then
            "h" <- "newh";;
            "level" <- "old_level";;
            !("idxs" +ₗ "level")
          else
            "build_index_chain_4" []) []
    )%V.

  Definition build_index_chain :=
    (λ: [ "x"; "z"; "level"; "next"; "k" ],
     let: "h" := !ˢᶜ ("x" +ₗ #0) in
     let: "idx" :=
       let: "max" := !ˢᶜ ("h" +ₗ #3) in
       if: "level" ≤ "max"
       then build_index_chain_1 [ "z"; "level" ]
       else
        ("level" <- "max" + #1;;
         let: "idxs" := new [ "level" + #1%nat ] in
         let: "idx" := build_index_chain_2 [ "z"; "level"; "idxs" ] in
         build_index_chain_4 [ "x"; "h"; "idx"; "level"; "idxs" ])
     in "next" [ "x"; "h"; "level"; "idx"; "k" ]
    )%V.

  Definition insert_index_chain :=
    (λ: [ "x"; "h"; "level"; "idx"; "k" ],
     (rec: "insert_index_chain" [ "insertion_level"; "outer" ] :=
        if: "outer" then
          (rec: "insert_index_chain_1" [ "j"; "q"; "r"; "t"; "inner" ] :=
             if: "inner" then
               let: "continue" := #true in
               if: "q" = #null then
                 "inner" <- #false;;
                 "outer" <- #false
               else if: "r" = #null then #()
               else
                 let: "n" := !ˢᶜ ("r" +ₗ #0) in
                 let: "tv" := !ˢᶜ ("n" +ₗ #1) in
                 if: "tv" = #null then
                   if: unlink [ "q"; "r" ] then
                     "inner" <- #false
                   else
                     "r" <- !ˢᶜ ("q" +ₗ #2);;
                     "continue" <- #false
                 else
                   let: "tk" := !ˢᶜ ("n" +ₗ #0) in
                   if: #1 ≤ compare [ "k"; "tk" ] then
                     "q" <- "r";;
                     "r" <- !ˢᶜ ("r" +ₗ #2);;
                     "continue" <- #false
                   else #();;
               if: "inner" then
                 if: "continue" then
                   if: "j" = "insertion_level" then
                     let: "lk" := link [ "q"; "r"; "t" ] in
                     let: "tn" := !ˢᶜ ("t" +ₗ #0) in
                     let: "tnv" := !ˢᶜ ("tn" +ₗ #1) in
                     if: "lk" then
                       if: "tnv" = #null then
                         find_node [ "x"; "k" ];;
                         "inner" <- #false;;
                         "outer" <- #false
                       else if: "insertion_level" = #1 then
                         "inner" <- #false;;
                         "outer" <- #false
                       else
                         "insertion_level" <- "insertion_level" - #1
                     else
                       "inner" <- #false
                   else
                     #();;
                   if: "inner" then
                     if: "continue" then
                       "j" <- "j" - #1;;
                       if: "insertion_level" ≤ "j" then
                         if: "j" + #1 ≤ "level" then
                           "t" <- !ˢᶜ ("t" +ₗ #1) 
                         else #()
                       else #();;
                       "q" <- !ˢᶜ ("q" +ₗ #1);;
                       "r" <- !ˢᶜ ("q" +ₗ #2)
                     else #()
                   else #()
                 else #()
               else #();;
               "insert_index_chain_1" [ "j"; "q"; "r"; "t"; "inner" ]
             else #()
          ) [ !ˢᶜ ("h" +ₗ #3); "h"; !ˢᶜ ("h" +ₗ #2); "idx"; #true ];;
          "insert_index_chain" [ "insertion_level"; "outer" ]
        else #()
     ) [ "level"; #true ]
    )%V.

  Definition do_get :=
    (rec: "do_get" [ "x"; "k" ] :=
       let: "n" := find_node [ "x"; "k"] in
       if: "n" = #null then
         #null
       else
         let: "v" := !ˢᶜ ("n" +ₗ #1) in
         if: "v" = #null then
           "do_get" [ "x"; "k" ]
         else
           Var "v"
    )%V.

  Definition make_map_impl :=
    #true%V.

  Definition get_impl :=
    do_get%V.

  Definition put_impl :=
    ((rec: "put" [ "x";"k";"v" ] := !ˢᶜ "x"))%V.

  Definition remove_impl :=
    #true%V.
 
End skiplist.