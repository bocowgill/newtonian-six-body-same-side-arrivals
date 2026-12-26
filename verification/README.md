# Local verification

The review target is `TwoArrivals.null_of_two_same_side_arrivals`, selected by [comparator.json](../comparator.json). The [Challenge](../Challenge.lean) includes the statement’s model definitions so it can be compiled using only Mathlib. The [Solution](../Solution.lean) imports the proof.

| Check | Result |
|---|---|
| Lake Solution build with `--wfail` | Passed |
| Lake Challenge build | Passed with its expected statement-placeholder warning |
| Standalone Challenge with only dependency paths | Passed with its expected statement-placeholder warning |
| Axioms of the full theorem | `propext`, `Classical.choice`, `Quot.sound` |
| Lean 4.36.0 Comparator on the full Challenge and Solution exports | Accepted |
| Local con-ron on the full and conditional Solution exports | Accepted |
| Palomar hosted preflight | [Full GitHub Actions workflow](https://github.com/bocowgill/newtonian-six-body-same-side-arrivals/actions/workflows/palomar-preflight.yml) |

The local Comparator used separate exports and ran without Linux isolation on macOS. The independent con-ron command checks the Solution export directly. The hosted verifier uses its own sandbox and provenance checks. [Palomar verification documentation](https://github.com/PalomarRegistry/PalomarSubmission#palomar-submission)

- [Lake proof build](build.log)
- [Challenge build](challenge-build.log)
- [Axiom report](axioms.log)
- [Full Comparator and con-ron transcript](full-check.log)
- [Supplemental conditional comparison transcript](conditional-check.log)

The conditional configuration selects `TwoArrivals.exists_arrivals_inverse_lipschitz`. It checks the estimate through binary exchange separately from the measure argument. It is supplemental to the proposed full-theorem submission.

## Reproduce

From the package root, with the manifest dependencies available:

```sh
lake --wfail build +Solution:olean
lake build +Challenge:olean
lake env lean verification/Axioms.lean
lake env sh verification/check-full.sh
```

The local build reused a pinned dependency cache through Lake package overrides. To use such a cache, pass the overrides path in `PALOMAR_PACKAGE_OVERRIDES` and use the same `--packages` flag in the enclosing `lake env` command.
