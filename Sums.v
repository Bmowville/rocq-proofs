From Stdlib Require Import Arith Ring.

(* Add f(1) through f(n). The empty sum is zero. *)
Fixpoint sum_to (f : nat -> nat) (n : nat) : nat :=
  match n with
  | 0 => 0
  | S k => sum_to f k + f (S k)
  end.

Definition triangle := sum_to (fun i => i).
Definition squares := sum_to (fun i => i * i).
Definition cubes := sum_to (fun i => i * i * i).

(* Clearing the denominators keeps the equalities exact in nat. *)
Theorem sum_integers (n : nat) :
  2 * triangle n = n * (n + 1).
Proof.
  induction n as [|n IH].
  - reflexivity.
  - change (2 * (triangle n + S n) = S n * (S n + 1)).
    rewrite Nat.mul_add_distr_l, IH.
    ring.
Qed.

Theorem sum_squares (n : nat) :
  6 * squares n = n * (n + 1) * (2 * n + 1).
Proof.
  induction n as [|n IH].
  - reflexivity.
  - change (6 * (squares n + S n * S n) =
            S n * (S n + 1) * (2 * S n + 1)).
    rewrite Nat.mul_add_distr_l, IH.
    ring.
Qed.

(* The sum of cubes is the square of the sum. *)
Theorem sum_cubes (n : nat) :
  cubes n = triangle n * triangle n.
Proof.
  induction n as [|n IH].
  - reflexivity.
  - change (cubes n + S n * S n * S n =
            (triangle n + S n) * (triangle n + S n)).
    rewrite IH.
    replace ((triangle n + S n) * (triangle n + S n)) with
      (triangle n * triangle n + (2 * triangle n + S n) * S n) by ring.
    rewrite sum_integers.
    ring.
Qed.

(* A block of n numbers starts at start + 1. *)
Theorem shifted_squares (start n : nat) :
  sum_to (fun i => (start + i) * (start + i)) n =
    n * (start * start) + 2 * start * triangle n + squares n.
Proof.
  induction n as [|n IH].
  - unfold triangle, squares. simpl. ring.
  - change (sum_to (fun i => (start + i) * (start + i)) n +
              (start + S n) * (start + S n) =
            S n * (start * start) + 2 * start * (triangle n + S n) +
              (squares n + S n * S n)).
    rewrite IH.
    ring.
Qed.

Example four_through_six :
  sum_to (fun i => (3 + i) * (3 + i)) 3 = 77.
Proof. reflexivity. Qed.
