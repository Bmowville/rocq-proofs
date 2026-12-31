# Three proof projects in Rocq (Coq)

[![Rocq proofs](https://github.com/Bmowville/rocq-proofs/actions/workflows/proofs.yml/badge.svg?branch=main)](https://github.com/Bmowville/rocq-proofs/actions/workflows/proofs.yml)

These examples cover stable sorting, the Euclidean algorithm and sums of
consecutive numbers. Rocq checks 13 theorems, 3 supporting lemmas and 5 examples.

| File | Main question |
| --- | --- |
| [StableSort.v](StableSort.v#L81-L116) | If two records have the same key, which one comes first? |
| [Euclid.v](Euclid.v#L8-L62) | Why does taking a remainder preserve all common divisors? |
| [Sums.v](Sums.v#L15-L64) | How can one sum formula help prove another? |

## Stable sorting

Suppose two flights are each 10 minutes late. Flight 42 is listed before
flight 17. Sorting by delay alone allows either order. A stable sort must
keep flight 42 first.

| Input | Possible output | Sorted by delay? | Same records? | Stable? |
| --- | --- | --- | --- | --- |
| 42, 17 | 42, 17 | Yes | Yes | Yes |
| 42, 17 | 17, 42 | Yes | Yes | No |

The [counterexample](StableSort.v#L132-L146) proves that the first two checks
can pass even when the order of a tie is wrong. This matters in the code
because the function sorts the tail first. When the keys match, it must put
the earlier record in front of the later one.

The [general proof](StableSort.v#L106-L116) covers any list of records with a
natural number key. The output is in order, every copy of each record is
preserved, and filtering for any one key gives the same list before and after
sorting. The [flight example](StableSort.v#L119-L130) includes a duplicate
record. All flight numbers and delays are fictional.

## Euclid's algorithm

Start with 48 and 18. Divide the first number by the second. The next pair
is the second number followed by the remainder.

```text
(48, 18) -> (18, 12) -> (12, 6) -> (6, 0)
```

For example, 48 = 2 * 18 + 12. Any divisor of both 48 and 18 also divides
12. The reverse holds too. A divisor of 18 and 12 divides 48.

[The proof](Euclid.v#L8-L62) applies that argument at each step. The second
number gets smaller until it reaches zero. At the end the answer
divides both inputs, and every common divisor divides the answer. A
[separate theorem](Euclid.v#L64-L72) checks agreement with the standard
library for all natural numbers, including zero.

## Sums by induction

The sum of the first five positive integers is 15. The sum of their squares
is 55. The sum of their cubes is 225, which is also 15 squared.

[The induction proofs](Sums.v#L15-L49) work for any number of terms, including
zero. The proof for cubes uses the earlier formula for the sum of integers.
[One more proof](Sums.v#L51-L64) handles blocks of consecutive squares that
start above 1. For example, 4^2 + 5^2 + 6^2 = 77.

## Run the checks

Tested with Rocq 9.1.1 and rocq-stdlib 9.0.0. From this folder, run the
following command with Rocq and a POSIX shell installed.

```sh
sh check.sh
```

Alternatively, with Docker in PowerShell or a POSIX shell, run this from
the project folder. It copies the sources into a temporary container and
leaves the files on your computer unchanged.

```sh
docker run --rm --network none -v "${PWD}:/src:ro" rocq/rocq-prover:9.1 sh -ec 'cd /tmp && cp /src/*.v /src/check.sh . && sh check.sh'
```

[check.sh](check.sh) compiles the three files. [Audit.v](Audit.v) checks the
assumptions for all 21 proofs and runs the examples. Finally, `rocq check`
checks the compiled proofs and their dependencies. The expected summary
includes `Axioms: <none>`.
