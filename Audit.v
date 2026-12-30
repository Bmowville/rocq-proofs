From Stdlib Require Import List.
Import ListNotations.
Require Import Euclid Sums StableSort.

(* Ask Rocq which assumptions each proof uses. *)
Print Assumptions remainder_step.
Print Assumptions divides_euclid.
Print Assumptions euclid_correct.
Print Assumptions agrees_with_library.
Print Assumptions gcd_48_18.
Print Assumptions both_zero.

Print Assumptions sum_integers.
Print Assumptions sum_squares.
Print Assumptions sum_cubes.
Print Assumptions shifted_squares.
Print Assumptions four_through_six.

Print Assumptions insert_keeps_records.
Print Assumptions sort_keeps_records.
Print Assumptions insert_ordered.
Print Assumptions sort_ordered.
Print Assumptions insert_preserves_ties.
Print Assumptions sort_stable.
Print Assumptions stable_sort_correct.
Print Assumptions sorted_flights.
Print Assumptions tie_order.
Print Assumptions sorted_permutation_can_reverse_ties.

(* Run the same definitions used in the proofs. *)
Eval vm_compute in euclid 48 18.
Eval vm_compute in (triangle 5, squares 5, cubes 5).
Eval compute in sort fst flights.
