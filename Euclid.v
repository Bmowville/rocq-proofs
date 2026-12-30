From Stdlib Require Import Arith Lia Recdef.

(* d is a common divisor of a and b if it divides both numbers. *)
Definition common (d a b : nat) : Prop :=
  Nat.divide d a /\ Nat.divide d b.

(* Replacing a by its remainder leaves exactly the same common divisors. *)
Theorem remainder_step (a b d : nat) (hb : b <> 0) :
  common d a b <-> common d b (a mod b).
Proof.
  pose proof (Nat.div_mod a b hb) as split_a.
  split.
  - intros [ha hd]. split.
    + exact hd.
    + replace (a mod b) with (a - b * (a / b)) by lia.
      apply Nat.divide_sub_r.
      * exact ha.
      * apply Nat.divide_mul_l. exact hd.
  - intros [hd hr]. split.
    + rewrite split_a at 1.
      apply Nat.divide_add_r.
      * apply Nat.divide_mul_l. exact hd.
      * exact hr.
    + exact hd.
Qed.

(* Each recursive call has a smaller second argument. *)
Function euclid (a b : nat) {measure id b} : nat :=
  match b with
  | 0 => a
  | S k => euclid (S k) (a mod S k)
  end.
Proof.
  intros. unfold id. apply Nat.mod_upper_bound. discriminate.
Defined.

(* A number divides the answer exactly when it divides both inputs. *)
Theorem divides_euclid (a b d : nat) :
  Nat.divide d (euclid a b) <-> common d a b.
Proof.
  revert a.
  induction b as [b IH] using lt_wf_ind.
  intro a. rewrite euclid_equation.
  destruct b as [|k].
  - split.
    + intro ha. split.
      * exact ha.
      * apply Nat.divide_0_r.
    + intros [ha _]. exact ha.
  - rewrite (IH (a mod S k) (Nat.mod_upper_bound a (S k) (Nat.neq_succ_0 k)) (S k)).
    symmetry. apply remainder_step. discriminate.
Qed.

(* The result divides both inputs and every common divisor divides it. *)
Theorem euclid_correct (a b : nat) :
  common (euclid a b) a b /\
  (forall d, common d a b -> Nat.divide d (euclid a b)).
Proof.
  split.
  - apply (proj1 (divides_euclid a b _)). apply Nat.divide_refl.
  - intros d hd. apply (proj2 (divides_euclid a b d)). exact hd.
Qed.

(* Compare with the standard library only after proving correctness. *)
Theorem agrees_with_library (a b : nat) : euclid a b = Nat.gcd a b.
Proof.
  destruct (euclid_correct a b) as [[ha hb] greatest].
  symmetry. apply Nat.gcd_unique.
  - exact ha.
  - exact hb.
  - intros d hda hdb. apply greatest. split; assumption.
Qed.

Example gcd_48_18 : euclid 48 18 = 6.
Proof. vm_compute. reflexivity. Qed.

Example both_zero : euclid 0 0 = 0.
Proof. rewrite euclid_equation. reflexivity. Qed.
