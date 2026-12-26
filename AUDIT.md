# Audit of two successive arrivals in the six-body problem

The target is the forward two-arrival case of [FreshTargets](RESEARCH-NOTE.md). There are six fixed positive masses, a compact set of regular initial data, and a fixed time horizon. In the scaled variables \(Q=V^2q\), \(U=v/V\), \(s=V^3(t-t_0)\), each flight lasts between fixed positive multiples of \(L\). The initial triple emits a uniformly nondegenerate elliptic pair \(B_1\). An exterior label \(d_1\) then joins that pair in a compact triple \(D_1\). A pair \(B_2\subset D_1\) departs and reaches a different exterior label \(d_2\). The sixth label may affect both flights. The draft assumes uniform lower bounds on pair distances, upper bounds on scaled speeds, bounded interaction windows, and the intercenter separation stated in the source.

## 1. Comparing two flights at equal phase

Use the Cartesian Kepler variables of the existing six-body proof. In physical scaled time, \(x\) and \(u\) are the binary's relative position and velocity and \(e=|u|^2/2-m/|x|\). The clock rate is \(\sqrt{-2e}/|x|\). The hypotheses bound the rate above and away from zero. They also keep the slow variables and the inverse chart in the region with uniform Lipschitz constants. At equal clock phase the two ordinary times can differ. The velocity variable of every center is its derivative with respect to physical scaled time.

Fix a phase interval \([0,K]\) with \(K\) comparable to \(L\), a cutoff parameter \(A\), and clock-space distances \(r(t)=A+t\), \(h(t)=A+K-t\). Interactions between the binary and its outgoing or incoming single have separation bounded below by fixed multiples of \(r\) or \(h\), respectively. All other cross-center interactions have separation bounded below by a fixed multiple of \(K\). A binary particle has bounded distance from its center, so increasing the fixed cutoff gives these lower bounds for the constituent particle distances too.

Let \(E(t)\) be the norm of the difference of the slow binary variables and the physical velocities of all centers. Let \(P(t)=\int_0^t E\), \(D\) be the maximum initial center-position error, \(b\) the initial outgoing-relative-position error, and \(y\) the final incoming-relative-position error. The difference of center-position derivatives in phase time is bounded by \(C E(t)\). Indeed each derivative is the product of the inverse clock rate and the center velocity. The rate factor is Lipschitz in the slow variables at common phase, and center velocities are uniformly bounded. The position-error bounds on the outgoing link, incoming link and far links are therefore respectively
\[
 b+CP(t),\qquad y+C(P(K)-P(t)),\qquad 2D+CP(t).
\]
The incoming estimate integrates backward from the recorded final separation.

A separated force term of length at least a fixed multiple of \(d\) has norm \(O(d^{-2})\) and a difference bound \(C d^{-3}\) times its argument difference. When the segment between the arguments could approach the origin, either their difference is less than half the lower separation and the derivative bound applies, or the sum of their individual force norms supplies the same bound. The difference in binary offsets is \(O(E)\) by the inverse chart. Multiplying by the clock or by the binary's slow forcing operator adds \(O(d^{-2}E)\) through the variation of the operator. The binary's internal forces cancel in its center acceleration, and the unforced binary field cancels in its slow chart. Summing all force terms gives
\[
 E(t)\le E(0)+\kappa\int_0^t
 \left[
 (r^{-2}+h^{-2}+K^{-2}) E
 + r^{-3}(b+P)
 + h^{-3}(y+P(K)-P)
 + K^{-3}(D+P)
 \right].
\]
The constant \(\kappa\) depends on the mass and geometric bounds. It is independent of \(A,K\) once \(A\ge1\) and \(K\) is larger than the cutoff.

## 2. A common bound for both endpoint regimes

Set \(S=E(0)+b+D/K^2\) and \(W(t)=S+y/h(t)^2\). If \(E(u)\le s+z/h(u)^2=:w(u)\) for nonnegative \(s,z\), then for \(u\le t\) one has \(P(u)\le u w(t)\). For the tail one has \(P(K)-P(u)\le (K-u)s+z/A\), because the integral of \(h^{-2}\) on any tail is at most \(1/A\).

The contributions linear in \(E,P\) in the displayed inequality have integral at most \(7w(t)/A\) if \(K\ge A\). The direct term costs at most \((2/A+1/K)w(t)\). The outgoing term costs at most \(w(t)/A\) since \(u\le r(u)\). The far term costs at most \(w(t)/K\). The incoming tail costs at most \(s/A+z/(A h(t)^2)\), using \(K-u\le h(u)\) and \(\int_0^t h^{-3}\le h(t)^{-2}\). These bounds follow from the elementary integrals of \(r^{-2}\) and \(h^{-2}\). The pointwise input not involving \(E,P\) is bounded by \((1+\kappa)W(t)\) after integration, using \(\int_0^t r^{-3}\le A^{-2}\), \(A\ge1\), and \(\int_0^t K^{-3}\le K^{-2}\).

Take \(A\ge14\kappa\) and \(M=\max(0,\max_{0\le u\le K}(E(u)-2(1+\kappa)W(u)))\). The envelope \(w=2(1+\kappa)W+M\) gives \(E(t)\le2(1+\kappa)W(t)+M/2\) for every \(t\). Thus \(M=0\). When \(y=0\) this bounds the supremum by \(O(E(0)+b+D/K^2)\). For arbitrary \(y\), integration gives
\[
 P(K)\le 2(1+\kappa)(K(E(0)+b)+D/K+y/A).
\]
There is no factor \(K\) on the final record discrepancy. This is the estimate needed for the second conditional inverse.

## 3. Propagation through the binary exchange

Fix all initial velocities, the initial triple's internal state and center, the two selected pairs, the discrete cut delays and the two ticks. Use translations to place the two initial triple centers at zero when comparing trajectories. Let \(D_*\) be the maximum difference in the three original exterior positions.

In each bounded delay the equations are compared at equal elapsed physical time from the preceding cut. The triples, including when their members change, have the uniform positive internal separation from the regular-arc hypotheses. For accelerations on the current triple, internal force differences are bounded by the relative triple-position discrepancy. Every other force difference is bounded by \(C L^{-3}\) times the full configuration discrepancy. These bounds also hold on the exterior bodies since all pairs involving an exterior body are far during the delay. Gronwall on the relative triple positions, all velocities, and \(L^{-3}\) times the full positions bounds their errors by a fixed multiple of their initial values. Integrating the velocity difference on the delay controls increments in absolute positions. At the initial launch this gives \(O(D_*/L^3)\) in the internal variables and velocities. The weaker \(O(D_*/L^2)\) bound suffices.

When the first record agrees, Section 2 gives \(O(D_*/L^2)\) at the first tick in all center velocities and the restored binary state. Every center-position error changes by at most \(O(D_*/L)\). Since \(Y_1=Q_{d_1}-Q_{B_1}\) agrees, the arriving label's position error at the tick is exactly the binary-center error. The differences within \(D_1=B_1\cup\{d_1\}\) are consequently \(O(D_*/L^2)\), whereas its common translation may be \(O(D_*/L)\). The preceding estimates for a bounded delay apply to \(D_1\) and preserve these two distinct orders. Both the internal state of any pair in \(D_1\) and its separation from the departing single use only relative data, so the \(O(D_*/L)\) translation never enters its launch error. The same conclusion holds whether or not this pair includes \(d_1\). The new arriving label \(d_2\) has original exterior position error plus \(O(D_*/L)\) at the second launch.

For the first record alone, the integrated bound and the clock-space displacement estimate give \(|\Delta Z_1|\le C(D_*/L+|\Delta Y_1|)\). With \(\Delta Y_1=0\) the first tick preserves the bounds above, so the same calculation on flight two gives \(|\Delta Z_2|\le C(D_*/L+|\Delta Y_2|)\). At the first replacement all other exterior positions are fixed. At the second, the first record and the last unprocessed exterior position are fixed. Thus \(D_*=\max(|\Delta Z_1|,|\Delta Z_2|)\) in the second replacement, and \(|\Delta Z_1|\le CD_*/L\). Taking \(L\) above a fixed threshold gives the required inverse Lipschitz bound for each replacement. This comparison lets the future arriving label affect all earlier dynamics.

## 4. Finite-volume reduction

Choose a fixed physical scaled cutoff well inside both flights. The clock speed has fixed upper and lower bounds, so taking the last integer phase tick before the terminal cutoff discards only a bounded time interval. At the next launch the elapsed time since the preceding tick is taken from a finite integer list in scaled physical time. The possible ticks on each flight cost \(O(L)\). The arrival records have bounded norm because the original contacts are compact and the tick precedes them by a bounded duration. The signs of the clock derivative and the time bounds give uniqueness of these ticks once the integers are fixed. At a tick, positions and velocities on the two motions are compared at their own physical times. The use of elapsed time in each delay is legitimate because the full Newtonian equation is autonomous.

For fixed bounds and discrete choices the sets of allowed trajectories may be exhausted by compact sets of time-normalized collision-free arcs with bounded positions and velocities and fixed positive separation. The Newtonian integral equation on such sets has a continuous cutoff vector field, and the derivative bounds give equicontinuity. The constraints on the cuts and phase integrals are continuous there. Projection onto initial states and record coordinates is compact. The inverse Lipschitz argument applies to the compact graphs and their two successive images, so each Fubini step is taken on a Borel set.

After the two replacements, fix the total center data, the two initial relative triple positions, the five independent velocities relative to the total center, and both records. The two removed exterior positions have diameter \(O(1)\) on this fiber. Indeed both conditioned discrepancies are \(O(D_*/L)\), and the diameter of the original exterior-position box is \(O(L)\). Use positions measured relative to the first label of the initial triple. If \(P_i=U_i-U_{\rm all}\) and \(Z_i=Q_i-Q_0\), conservation bounds
\[
 \left\|\sum_i m_i Z_i\times P_i\right\|=
 \left\|\sum_i m_i Q_i\times U_i-M Q_{\rm all}\times U_{\rm all}\right\|=O(V).
\]
The controlled variation of the two removed positions changes their spin contribution by \(O(1)\). At fixed velocity \(P_*\) the last position therefore lies in a translated transverse cylinder. The shift can depend on the other fixed data and on \(P_*\), so slice in velocity first. On a dyadic shell where \(\|P_*\|\asymp r\), the volume bound for the position is \(O(L(V/r)^2)\) and the velocity shell costs \(O(r^3)\). Summing gives \(O(LV^2)\). The velocity-zero slice has zero measure.

The linear phase scaling has Jacobian \(V^{-18}\). The scaled total-center position and velocity occupy volume \(O(V^3)\) because their radii are \(O(V^2)\) and \(O(V^{-1})\). The internal positions, the other four relative velocities and the two records occupy bounded volume. Summing over \(O(L^2)\) tick pairs yields physical snapshot volume \(O(V^{-13}L^3)\). The horizon implies \(L\lesssim V^3\), so this is \(O(V^{-4})\). At any initial point that realizes the event, a physical interval of times of length comparable to \(V^{-3}\) contains such snapshots. The Newtonian occupation estimate costs a factor \(O(V^3)\), giving \(O(V^{-1})\). Rounding both scales down to dyadic ones only changes fixed constants. The number of eligible distance scales at a given dyadic speed scale is logarithmic. The resulting speed-scale estimates are summable.

The analytic comparison and compact-set replacement estimates have machine-checked proofs. [The handoff](HANDOFF.md) records the current scope of the Lean proof of the last step.
