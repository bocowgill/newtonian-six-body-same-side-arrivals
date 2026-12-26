# Two successive same-side arrivals in the Newtonian six-body problem

The target is a Lebesgue-null set of initial conditions for two successive long flights with uniformly nondegenerate elliptic binaries. The first exterior body may enter the binary for the second flight. Both flights occur in the same forward time direction on a regular Newtonian trajectory.

- [Challenge.lean](Challenge.lean) states the theorem and defines its hypotheses using only Mathlib imports. [TwoArrivals/Main.lean](TwoArrivals/Main.lean) proves the corresponding declaration in the proof project. [comparator.json](comparator.json) selects it for verification.
- [AUDIT.md](AUDIT.md) gives the mathematical proof and the volume calculation.
- [SUBMISSION-DRAFT.md](SUBMISSION-DRAFT.md) contains the Palomar submission text.
- [verification/README.md](verification/README.md) records the local check scope and reproduction commands.

The conditional comparison fixes the first arrival vector before estimating the effect of the second. Its uniform displacement estimate is what permits two successive changes of exterior position coordinates in the phase-volume proof.

Bo Cowgill is the author and responsible maintainer. He confirmed that he reviewed the formalization and approved publication. New project material is licensed under [Apache-2.0](LICENSE). [Formalization metadata](formalization.yaml)

This project uses Lean 4.36.0 and pinned Mathlib. The modules in `SixBody/` come from the [earlier two-sided encounter project](https://github.com/bocowgill/newtonian-six-body-encounters/tree/1da199e966e170256bd6ae3da49761a2ddc4b14f). `FiveBodyGlobalMotion/` contains the requisite modules from Toru Tanaka’s five-body development, including the [upstream MIT notice](FiveBodyGlobalMotion/UPSTREAM-MIT.txt).
