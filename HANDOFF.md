# Review and handoff

The full theorem is `TwoArrivals.null_of_two_same_side_arrivals`. [Challenge.lean](Challenge.lean) contains the definitions used by the statement and imports only Mathlib. [TwoArrivals/Main.lean](TwoArrivals/Main.lean) proves it, and [comparator.json](comparator.json) selects it for verification. The scope is jointly unbounded speed and length scales in a finite horizon, with the uniform regularity, ellipticity, separation and speed hypotheses in `HasTwoArrivals`. The exception is null in the full initial phase space.

## Proof map

- [FlightIntegration.lean](TwoArrivals/FlightIntegration.lean) bounds the change in position error by \(O(KS+y)\) over a phase interval of length \(K\). Here \(S\) combines the launch errors with the far position error divided by \(K^2\), and \(y\) is the final arrival error. This retains a uniform coefficient on \(y\).
- [TwoLegs.lean](TwoArrivals/TwoLegs.lean) shows that when the first record agrees, relative positions within the new triple and all velocities agree to \(O(D/L^2)\), for initial exterior discrepancy \(D\). The next binary can use any two members of that triple. [ConditionalInverse.lean](TwoArrivals/ConditionalInverse.lean) gives both inverse Lipschitz tests explicitly.
- [EventUnique.lean](TwoArrivals/EventUnique.lean) proves that fixed phase ticks and fixed launch delays produce a unique record pair on the compact event. [EventVolume.lean](TwoArrivals/EventVolume.lean) checks both conditional position replacements. The second conditions on the first arrival record.
- [WindowVolume.lean](TwoArrivals/WindowVolume.lean) takes velocity slices so that the angular window can have a shift depending on that velocity. [SnapshotConstraints.lean](TwoArrivals/SnapshotConstraints.lean) connects this estimate to the conserved quantities and geometric bounds. [SliceBudget.lean](TwoArrivals/SliceBudget.lean) proves the \(O(W^5L)\) normalized phase-volume estimate per fixed tick pair, and [ItineraryRegion.lean](TwoArrivals/ItineraryRegion.lean) sums over the \(O(L^2)\) tick pairs.
- [ScheduledCuts.lean](TwoArrivals/ScheduledCuts.lean), [RawReplay.lean](TwoArrivals/RawReplay.lean), and [RawSnapshot.lean](TwoArrivals/RawSnapshot.lean) cover every eligible scaled arc by a compact replay event. The first launch occurs a fixed delay after observation. The second launch occurs a fixed elapsed time after the first tick. The shared delays avoid a further time-discretization cost.
- [Dyadic.lean](TwoArrivals/Dyadic.lean) checks the rescaling of the original event. [DyadicOccupation.lean](TwoArrivals/DyadicOccupation.lean) and [Main.lean](TwoArrivals/Main.lean) give the occupation estimate and the summable dyadic bound \(O(W^{-1})\).

## Verification and registry handoff

[SUBMISSION-DRAFT.md](SUBMISSION-DRAFT.md) holds the registry description. [Formalization metadata](formalization.yaml) records Bo Cowgill as the author and responsible maintainer, his confirmed review, and the Apache-2.0 license. The earlier two-sided six-body and five-body material retain their provenance and license notices. [comparator.conditional.json](comparator.conditional.json) independently checks the conditional comparison.

The [GitHub preflight](https://github.com/bocowgill/newtonian-six-body-same-side-arrivals/actions/workflows/palomar-preflight.yml) checks the full `comparator.json` configuration. To submit after authorization, use the immutable commit recorded by that successful run. [Palomar submission workflow](https://github.com/PalomarRegistry/PalomarSubmission#palomar-submission)

The build and local verification commands are in [verification/README.md](verification/README.md).
