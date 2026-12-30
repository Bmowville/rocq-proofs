From Stdlib Require Import Arith Lia List Sorting.Permutation Sorting.Sorted.
Import ListNotations.

Section ByKey.

Context {A : Type} (key : A -> nat).

Definition before (x y : A) : Prop := key x <= key y.

(* The tail is sorted first. Put x before any later item with the same key. *)
Fixpoint insert (x : A) (xs : list A) : list A :=
  match xs with
  | [] => [x]
  | y :: ys =>
      if key x <=? key y then x :: xs else y :: insert x ys
  end.

Fixpoint sort (xs : list A) : list A :=
  match xs with
  | [] => []
  | x :: rest => insert x (sort rest)
  end.

(* Permutation keeps every copy of every record, even identical copies. *)
Lemma insert_keeps_records (x : A) (xs : list A) :
  Permutation (x :: xs) (insert x xs).
Proof.
  induction xs as [|y ys IH].
  - reflexivity.
  - simpl. destruct (key x <=? key y).
    + reflexivity.
    + eapply perm_trans.
      * apply perm_swap.
      * apply perm_skip. exact IH.
Qed.

Theorem sort_keeps_records (xs : list A) : Permutation xs (sort xs).
Proof.
  induction xs as [|x xs IH].
  - reflexivity.
  - simpl. eapply perm_trans.
    + apply perm_skip. exact IH.
    + apply insert_keeps_records.
Qed.

Lemma insert_ordered (x : A) (xs : list A) :
  StronglySorted before xs -> StronglySorted before (insert x xs).
Proof.
  intro ordered.
  induction ordered as [|y ys ordered IH earlier].
  - simpl. constructor; constructor.
  - simpl. destruct (key x <=? key y) eqn:cmp.
    + apply Nat.leb_le in cmp.
      constructor.
      * constructor; assumption.
      * constructor.
        -- exact cmp.
        -- rewrite Forall_forall in earlier |- *.
           intros z hz. unfold before in *.
           exact (Nat.le_trans _ _ _ cmp (earlier z hz)).
    + apply Nat.leb_gt in cmp.
      constructor.
      * exact IH.
      * apply (Permutation_Forall (P := before y) (insert_keeps_records x ys)).
        constructor.
        -- unfold before. lia.
        -- exact earlier.
Qed.

Theorem sort_ordered (xs : list A) : StronglySorted before (sort xs).
Proof.
  induction xs as [|x xs IH].
  - constructor.
  - simpl. apply insert_ordered. exact IH.
Qed.

(* Read back the records with key k, in the order they appear. *)
Definition at_key (k : nat) (xs : list A) : list A :=
  filter (fun x => key x =? k) xs.

Lemma insert_preserves_ties (x : A) (xs : list A) (k : nat) :
  at_key k (insert x xs) = at_key k (x :: xs).
Proof.
  unfold at_key.
  induction xs as [|y ys IH].
  - reflexivity.
  - simpl. destruct (key x <=? key y) eqn:cmp.
    + reflexivity.
    + simpl. rewrite IH. simpl.
      destruct (key x =? k) eqn:hx, (key y =? k) eqn:hy; try reflexivity.
      (* Both keys cannot equal k if x belongs strictly after y. *)
      apply Nat.leb_gt in cmp. apply Nat.eqb_eq in hx. apply Nat.eqb_eq in hy.
      lia.
Qed.

Theorem sort_stable (xs : list A) (k : nat) :
  at_key k (sort xs) = at_key k xs.
Proof.
  induction xs as [|x xs IH].
  - reflexivity.
  - change (at_key k (insert x (sort xs)) = at_key k (x :: xs)).
    rewrite insert_preserves_ties.
    unfold at_key in *. simpl. rewrite IH. reflexivity.
Qed.

Theorem stable_sort_correct (xs : list A) :
  StronglySorted before (sort xs) /\
  Permutation xs (sort xs) /\
  (forall k, at_key k (sort xs) = at_key k xs).
Proof.
  split.
  - apply sort_ordered.
  - split.
    + apply sort_keeps_records.
    + apply sort_stable.
Qed.

End ByKey.

(* Each pair is a delay in minutes and a flight number. *)
Definition flights : list (nat * nat) :=
  [(10, 42); (0, 7); (10, 42); (5, 8); (10, 17)].

Example sorted_flights :
  sort fst flights = [(0, 7); (5, 8); (10, 42); (10, 42); (10, 17)].
Proof. reflexivity. Qed.

Example tie_order :
  at_key fst 10 (sort fst flights) = [(10, 42); (10, 42); (10, 17)].
Proof. reflexivity. Qed.

(* Sorting and keeping every copy of each record do not guarantee stability.
   Swapping these two flights passes both checks but reverses the tie. *)
Theorem sorted_permutation_can_reverse_ties :
  let input := [(10, 42); (10, 17)] in
  let output := [(10, 17); (10, 42)] in
  StronglySorted (before fst) output /\
  Permutation input output /\
  at_key fst 10 output <> at_key fst 10 input.
Proof.
  cbv zeta. split.
  - repeat constructor.
  - split.
    + apply perm_swap.
    + discriminate.
Qed.
