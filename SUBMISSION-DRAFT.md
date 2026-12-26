# Palomar submission draft

**Title**

A null set for two successive same-side arrivals in the Newtonian six-body problem

**Proposed declaration**

`TwoArrivals.null_of_two_same_side_arrivals` in [Challenge.lean](Challenge.lean)

**Abstract**

Fix six positive point masses moving under Newtonian gravity in three dimensions. A triple emits an elliptic binary on a long flight. An exterior body joins the binary to form another triple. Any binary in that triple may depart on a second long flight and meet a different exterior body. Under uniform bounds on scaled velocities, binary nondegeneracy and the stated flight separations, the initial states in a compact collision-free set that realize this itinerary at jointly unbounded speed and distance scales in a fixed finite time interval have Lebesgue measure zero.

**Proof summary**

Compare regular trajectories at equal Sundman phase within each flight, and at equal elapsed scaled time within each bounded delay. The force comparison distinguishes the departing edge, the arriving edge and the far pairs. An integral bound on the phase-state difference controls the total drift with a uniform coefficient on the final arrival discrepancy. Equal first-arrival vectors control all velocities and the relative positions in the resulting triple to order \(D/L^2\). This applies to every choice of the second binary. The two estimates let us replace the original exterior positions by the arrival vectors in successive conditional volume bounds. Conserved angular momentum gives a transverse saving in the last exterior position. A dyadic occupation estimate gives the null result.

**Relationship to prior work**

The result reuses the Newtonian dynamics, elliptic-binary change of variables and occupation framework of the earlier six-body project. The proof here compares successive flights through an exchange in one time direction. Its new step is the conditional inverse estimate after fixing the first arrival record. [Two-sided six-body project](https://github.com/bocowgill/newtonian-six-body-encounters/tree/1da199e966e170256bd6ae3da49761a2ddc4b14f)

## Checked conditional result

**Title**

Conditional inverse Lipschitz bounds for two successive Newtonian arrivals

**Declaration**

`TwoArrivals.exists_arrivals_inverse_lipschitz` in [TwoArrivals/ConditionalInverse.lean](TwoArrivals/ConditionalInverse.lean), selected by [comparator.conditional.json](comparator.conditional.json).

**Abstract**

Fix the masses, the initial triple, the participating labels, and two well-separated Newtonian flights with uniformly nondegenerate elliptic binaries. The initial velocity data, the other members of the first triple and the last exterior position are held fixed on each fiber. For sufficiently long flights, the first arrival record determines the first starting exterior position with an inverse Lipschitz bound if the second starting exterior position is fixed. When the first arrival record is fixed instead, the second record determines the second starting position with a uniform inverse Lipschitz bound. The result allows the first arriving body to form part of the second binary.

**Verification**

The conditional proof builds with warnings treated as errors. Its only axioms are `propext`, `Classical.choice`, and `Quot.sound`. The local Comparator accepted the independently exported declaration, and con-ron replayed the solution export. The local Comparator ran without Linux isolation on macOS. See [verification/README.md](verification/README.md).

## Review status

The full declaration in `Challenge.lean` is proved in `TwoArrivals/Main.lean`. It checks in Lean with warnings treated as errors. The full local Comparator check accepted the Challenge and Solution exports, and con-ron accepted the full Solution export. The smaller conditional declaration is available as a supplemental check. The full theorem is the proposed registry entry.

Bo Cowgill is the author and responsible maintainer. He confirmed that he reviewed the formalization and approved publication. New material is licensed under Apache-2.0. Reused sources retain their licenses, including Toru Tanaka’s MIT-licensed five-body modules. [Formalization metadata](formalization.yaml)

Use `comparator.json` for the full theorem. The [GitHub preflight](https://github.com/bocowgill/newtonian-six-body-same-side-arrivals/actions/workflows/palomar-preflight.yml) runs the full mechanical check on the selected commit. Registry intake is a separate step. [Palomar submission documentation](https://github.com/PalomarRegistry/PalomarSubmission#palomar-submission)
