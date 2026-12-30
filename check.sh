#!/bin/sh
set -eu
cd "$(dirname "$0")"
rocq --version

for file in Euclid.v Sums.v StableSort.v; do
  echo "Checking $file"
  rocq compile -q "$file"
done

# Each proof should stand on its own without extra assumptions.
audit=$(rocq compile -q Audit.v)
expected=$(grep -c '^Print Assumptions ' Audit.v)
checked=$(printf '%s\n' "$audit" | grep -c '^Closed under the global context$' || true)
if [ "$checked" -ne "$expected" ] || [ "$checked" -eq 0 ]; then
  printf '%s\n' "$audit"
  echo "An assumption check failed." >&2
  exit 1
fi
echo "$checked proofs closed under the global context."
printf '%s\n' "$audit" | sed '/^Closed under the global context$/d'

# Check the compiled files and the libraries they use.
report=$(rocq check -silent -o Euclid Sums StableSort 2>&1) || {
  printf '%s\n' "$report" >&2
  exit 1
}
printf '%s\n' "$report"
printf '%s\n' "$report" | grep -q 'Axioms: <none>'
echo "All checks passed."
