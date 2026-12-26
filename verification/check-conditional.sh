#!/bin/sh
set -eu
if [ -n "${PALOMAR_PACKAGE_OVERRIDES:-}" ]; then
  set -- "--packages=$PALOMAR_PACKAGE_OVERRIDES"
else
  set --
fi
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT HUP INT TERM
targets='Quot Quot.mk Quot.lift Quot.ind TwoArrivals.exists_arrivals_inverse_lipschitz propext Quot.sound Classical.choice Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Nat String String.mk Char optParam autoParam semiOutParam outParam'
for module in ConditionalChallenge TwoArrivals.ConditionalInverse; do
  # This literal list is split into declaration arguments by the shell.
  leanexport "$module" -- $targets > "$scratch/$module.export"
done
if [ "$(uname -s)" = Darwin ]; then
  lake "$@" comparator --config comparator.conditional.json \
    --challenge-from-export "$scratch/ConditionalChallenge.export" \
    --solution-from-export "$scratch/TwoArrivals.ConditionalInverse.export" --inadvisably-no-sandbox
else
  lake "$@" comparator --config comparator.conditional.json \
    --challenge-from-export "$scratch/ConditionalChallenge.export" \
    --solution-from-export "$scratch/TwoArrivals.ConditionalInverse.export"
fi
"$(lean --print-prefix)/bin/con-ron" --jobs=2 "$scratch/TwoArrivals.ConditionalInverse.export"
