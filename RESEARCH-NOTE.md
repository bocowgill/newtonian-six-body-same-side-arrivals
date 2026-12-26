# Controlling successive encounters with new bodies

> **Informal draft, December 26, 2026.** Independent review is outstanding. See the [Research handoff](HANDOFF.md) and [review checklist](REVIEW.md).

**Status.** Candidate partial theorem. This is a self-contained continuation of the binary phase argument in [Six-body flights](SixBodyFlights.md), §2. It needs independent checking. It gives no classification of general singularities.

## 1. A finite itinerary

Fix \(n\ge5\), positive masses, compact regular initial data \(K_0\) and \(T<\infty\). Use the Newtonian equations in [Phase volume](PhaseVolume.md). Use a scale \(V\to\infty\), units \(Q=V^2 q,\ U=v/V,\ s=V^3(t-t_0)\), and a second scale \(1\ll L\lesssim V^3\). In these units the equations are unchanged. All distances and times describing the itinerary below are in the scaled units. A binary has state \(a=(x,x')\) given by its relative displacement and velocity, and specific energy \(e_K=|x'|^2/2-(m_i+m_j)/|x|\). Centers are mass-weighted.

Let \(p=n-4\). Start with a specified triple \(D_0\) and specify \(p\) distinct labels \(d_1,\ldots,d_p\) outside it. One exterior label is left over. There are encounters at
\[
                 0=s_0<s_1<\cdots<s_p ,
                 \qquad c L\le s_j-s_{j-1}\le C L .
\]
All physical times are in \([0,T]\), on one regular trajectory. Assume throughout \([0,s_p]\) that all speeds are at most \(C\) and all pair distances at least \(c\). At zero all distances are at most \(CL\). For each \(1\le j\le p\), choose a binary \(B_j\subset D_{j-1}\) and let \(D_j=B_j\cup\{d_j\}\). At \(s_j\) the diameter of \(D_j\) is at most \(C\), also for \(j=0\).

On the \(j\)-th flight, from \(s_{j-1}+H\) to \(s_j-H\), for fixed \(H\), assume the following.

* The binary \(B_j\) satisfies \(|x|\le C,\ e_K\le-c,\ |x\times x'|\ge c\).
* Regard \(B_j\) as one center and all others as singles. The distance between it and the departing single in \(D_{j-1}\setminus B_j\) is at least \(c(s-s_{j-1})\). Its distance to the arriving single \(d_j\) is at least \(c(s_j-s)\). All other center distances are at least \(cL\).

No assumption about which two bodies leave the next encounter as a binary is needed beyond the indicated choices. The constants \(0<c<1<C,\ H\ge1\) are fixed.

**Claim.** The initial data with such itineraries at arbitrarily large \(V\) and \(L\) tending to infinity form a Lebesgue null set. The same conclusion holds if some encounters are traced from \(D_0\) into the past and the rest into the future, with the same conditions on the two lists separately and with **all** new labels distinct across the two lists. Only the sum of the two list lengths needs to equal \(p\).

The main issue is the effect of distant particles on an earlier encounter. An error of order \(L^{-1}\) in orbital frequency over a flight of length \(L\) changes binary phase by order one. We compare motions at a common accumulated Kepler phase, retaining a discrete revolution count for each flight. At a given count, the full three-dimensional separation at arrival will replace the initial position of the new particle.

## 2. Comparing one flight

On an interval of an elliptic flight set
\[
  \theta(0)=0,\qquad d\theta/ds=\omega(a)=(-2e_K(a))^{3/2}/(m_i+m_j),
                    \qquad z=F_{-\theta}(a),
\]
where \(F\) is the smooth circle action proved in [Six-body flights](SixBodyFlights.md), §2. Reset the origin of \(s\) at the start of the interval. Thus \(a=F_\theta(z)\), and \(ds/d\theta=\lambda(z)=1/\omega(z)\) is bounded above and below. In what follows write \(t=\theta\), **only for the comparison on this flight**. End the interval at the integer tick \(K=2\pi k\asymp L\). Compare two motions with this same \(k\). Require throughout both that the departing center distance is \(\ge c_1(A+t)\), the arriving one is \(\ge c_1(A+K-t)\), and other center distances are \(\ge c_1 L\). Here \(c_1>0\) depends only on the original bounds and \(A\) is a sufficiently large fixed constant. We will arrange these conditions by cutting off a fixed length at each end.

Use \(X_i,W_i\) for the positions and velocities of the centers, the latter velocities in the original scaled time \(s\). Let \(\Delta\) denote the difference between the two motions at common phase. Write
\[
 \begin{split}
 E(t)&=|\Delta z(t)|+\sum_i|\Delta W_i(t)|,\qquad
 P(t)=\int_0^t E(u)\,du,\qquad D=\max_i|\Delta X_i(0)|,\\
 b&=|\Delta(X_{\rm dep}-X_B)(0)|,\qquad
 y=|\Delta(X_{\rm arr}-X_B)(K)|,\\
 r(t)&=A+t,\qquad h(t)=A+K-t .
 \end{split}
\]
A common spatial translation of either motion is harmless. The velocities obey uniform bounds. Since \(dX_i/dt=\lambda(z)W_i\),
\[
        |\Delta X_i(t)-\Delta X_i(0)|\le C_0 P(t).                  \tag{60}
\]
Thus the two distinguished relative positions differ by at most \(b+2C_0P(t)\) and \(y+2C_0(P(K)-P(t))\), respectively, the second estimate obtained by integrating backward.

### 2.1. Difference inequality

With constants independent of large \(A,L\), for \(K\ge 2A\),
\[
\begin{split}
 E(t)\le E(0)+C_2\int_0^t \big\{&
    (r^{-2}+h^{-2}+L^{-2})E
       +r^{-3}(b+P(u))\\
   &+h^{-3}(y+P(K)-P(u))+L^{-3}(D+P(u))\big\}\,du ,             \tag{61}
\end{split}
\]
where \(r,h,E\) in the integral are evaluated at \(u\).

Indeed \(dW_i/dt\) is \(\lambda\) times the acceleration of that center with internal forces canceled. The equation for \(z\) is \(\lambda D_aF_{-t}(a)(0,f)\), where \(f\) is the difference of the external accelerations on the binary. The transformation cancels the two-body field exactly. All smooth coefficients and their Lipschitz constants on the compact elliptic region are bounded uniformly in phase. An interaction whose center distance is at least \(c_1 d\) contributes \(O(d^{-2})\), with difference bounded by
\[
          C(d^{-2}E+d^{-3}|\Delta(X_i-X_j)|).
\]
For this use \(|\Delta a|\lesssim|\Delta z|\) at common phase, bounded binary size and \(A\) large. For arguments separated by more than a fixed fraction of \(d\), the two separate force bounds give the same Lipschitz estimate as the derivative does for closer arguments. Substituting the relative position bounds gives (61). No derivative of a long-time scattering map enters.

### 2.2. Two consequences

First, if \(y=0\), then
\[
           \sup_{[0,K]} E\le C(E(0)+b+D/L^2).                      \tag{62}
\]
Use \(P(u)\le u\sup E\) and \(P(K)-P(u)\le(K-u)\sup E\). The coefficient of \(\sup E\) on the right is at most \(C(1/A+1/L)\), which can be absorbed.

For arbitrary \(y\) we need a bound on **integrated** velocity error,
\[
             P(K)\le C\big(L(E(0)+b)+y+D/L\big).                   \tag{63}
\]
Here is the weighted estimate that avoids multiplying the final error \(y\) by \(L\). Put
\[
          w(t)=1/K+A/h(t)^2,\qquad M=\sup_{[0,K]} E(t)/w(t).
\]
Then \(P(K)\le2M\) and \(P(u)\le2Mu/K\) since the integral of the second term in \(w\) up to \(u\) is \(Au/[(A+K)h(u)]\). The terms involving \(E,P\) on the right of (61) are bounded, after integration, by \(C M w(t)(1/A+1/L)\). In detail,

* \(\int_0^t h^{-2}w\le w(t)/A\) by monotonicity, and the \(L^{-2}\) term costs \(O(w(t)/L)\).
* For the \(r^{-2}w\) term use the same monotonicity. Also \(\int_0^t r^{-3} P(u)\,du\le C M/(AK)\).
* \(\int_0^t h^{-3}(P(K)-P(u))\,du\le M/h(t)^2\). The \(L^{-3}P\) term costs \(O(M/L^2)\).

The other terms are bounded by \(C(E(0)+b+y/h(t)^2+D/L^2)\). Divide by \(w(t)\), take the supremum, and absorb for large \(A\), then large \(L\). This proves (63). In (62) and (63) bounded comparability constants for \(K/L\) can be chosen independently of \(A\) once \(L\) is sufficiently large compared to \(A\).


## 3. Replacing the continuous times

Round \(V,L\) downward to adjacent dyadic values. This only changes uniform constants. In particular scaled velocities, lengths, energy, angular momentum and times change by bounded factors, and one may enlarge \(H\). Observe the system on the physical time grid of step \(V^{-3}\), at the first grid point on or after the central encounter. This changes the origin by at most one in scaled time, within the long forward itinerary. For a past-only itinerary use a preceding grid point. At this observation time the initial triple still has diameter \(O(1)\) and all speeds are bounded.

The following description gives a countable cover of all the itineraries. Fix a large \(A\) as in Section 2 and take \(B\) a sufficiently large fixed multiple of \(A+H+1\). On each flight start the phase clock at a time in
\([s_{j-1}+B,s_{j-1}+B+1]\). Use an **integer delay in scaled physical time** from the preceding tick, or from the grid observation for the first flight. This is possible since the interval has length one. Choose the last positive integer tick \(2\pi k_j\) at or before \(s_j-B\). The time between ticks is bounded above by a constant depending only on the elliptic bounds. The chosen tick is therefore within a fixed amount of \(s_j-B\). There are \(O(1)\) choices of every integer delay, including the first, and \(O(L)\) choices of each \(k_j\). The delays across a central interaction contain no long flights. They are chosen from a finite list even though the original encounter time was continuous.

The cut-off flights satisfy the hypotheses of Section 2 with a fixed \(c_1\), since \(ds/d\theta\) is bounded above and below. At each tick record the vector
\[
                    Y_j=(X_{d_j}-X_{B_j})(2\pi k_j).
\]
It lies in a ball of fixed radius by bounded speeds and the diameter bound at \(s_j\). In every intervening delay the participating triple has bounded diameter and all other pairs involving an exterior label are separated by \(\ge c_2 L\) for fixed \(c_2>0\). This follows at a cut from the flight distance bounds (the other distinguished single is then at distance comparable to \(L\)), and persists by bounded speeds over the fixed delay. The same assertion holds on the first delay, by tracing back from the first departure cut. Distances within the triple are bounded below by the regularity assumption. For two directions apply this construction in each direction from the same observation, reversing velocities in the past. A shift of at most one from \(s_0\) is absorbed in the first delay. Either list of positive length supplies the required exterior separation there.

For the count we can discard the original encounter times once these enlarged bounds, labels, integers and cuts are specified. With those fixed, a phase point determines all cuts and \(Y_j\) uniquely. The phase clock is strictly increasing, and is reset at each cut after a delay. All conditions used below can be imposed with closed bounds on compact sets. Indeed for fixed scales the initial variables are bounded, there is a uniform positive minimum distance, all speeds are bounded and the durations have bounded closed ranges. One can include the finitely many cut times as variables, use continuous dependence on compact regular segments, and project. Equivalently one can use a countable compact exhaustion. The recorded vectors are continuous on each compact set by uniqueness of the tick and continuous dependence. These observations also give measurable images for the successive variable replacements below.

## 4. Conditional control of the newly encountered particle

At the grid observation fix the total center variables, the internal relative state of \(D_0\), and all the remaining relative velocities. Take the exterior position variables to be
\[
                      Z_i=Q_i-Q_{D_0},\qquad i\notin D_0,
\]
using the scaled positions. Translate each motion to put \(Q_{D_0}=0\) for the comparison. The velocities agree initially, and \(|Z_i|\lesssim L\). For two such motions write
\(D_*=\max_{i\notin D_0}|\Delta Z_i|\).
Fix the labels and integers in Section 3. Order the contacts in one direction before those in the other, retaining their order within each direction. Write the resulting sequence as \(1,\dots,p\).

The following bounds hold uniformly on this set of motions:
\[
\begin{array}{ll}
 \Delta Y_1=\cdots=\Delta Y_{j-1}=0
    &\Longrightarrow\quad |\Delta Z_{d_i}|\le C D_*/L\quad(i<j),\\
    &\hphantom{\Longrightarrow\quad}
            |\Delta Z_{d_j}|\le C(D_*/L+|\Delta Y_j|).
\end{array}                                                        \tag{64}
\]
The first line also holds through \(p\) if all records agree.

To verify it, propagate along flights whose arrival records agree. At the start of each such flight the differences of **all** velocities and of the relative state in the departing triple are \(O(D_*/L^2)\). Every exterior label that has never participated in this direction has position difference \(\Delta Z_i+O(D_*/L)\). Each previously participating label, including the starting triple, has position difference \(O(D_*/L)\). Constants may grow with the number of flights, which is fixed.

Here are the induction details. At the observation these assertions hold exactly. On a bounded delay the relative and velocity errors of the participating triple are propagated by a bounded Lipschitz constant since all its distances are bounded below. The other accelerations and the external contributions to that triple have differences \(O(L^{-3})\) times the maximum position difference, by separation. More explicitly, velocity errors and the internal relative position errors satisfy an integral inequality with input \(C L^{-3}(D_*+\int \max_i|\Delta U_i|)\) in addition to a constant times these errors. Position increments are integrals of velocity errors on the common delay. Grönwall gives the asserted orders, including on the first delay.

On the next flight \(E(0)+b=O(D_*/L^2)\), \(D=O(D_*)\). If the record agrees then (62) and (60) give \(E=O(D_*/L^2)\) and all center position differences change by \(O(D_*/L)\). The actual binary state differs by \(O(D_*/L^2)\) at the tick by the common phase. The arriving single now has the same position difference as the binary center, since its recorded relative position agrees. Thus \(|\Delta Z_{d_i}|\lesssim D_*/L\), and its relative position error in the arrival triple is \(O(D_*/L^2)\). This supplies the next delay's assumptions, including when the binary membership changes.

For the flight whose record may differ, use (63) and (60) up to its tick. The change in each center position difference is \(O(D_*/L+|\Delta Y_j|)\). The initial arriving-minus-binary difference between the two motions on that flight is \(\Delta Z_{d_j}+O(D_*/L)\), because this arriving label is new. Its terminal value is \(\Delta Y_j\). This gives (64). In the other time direction restart the comparison at the observation. No estimates are needed on the part of a list after its last prescribed record.

## 5. The volume gain

For one fixed set of integers replace \(Z_{d_1}\) by \(Y_1\), then \(Z_{d_2}\) by \(Y_2\), and so on. At step \(j\) fix the earlier records, all not-yet-replaced positions other than \(Z_{d_j}\), and all initially fixed variables. By (64),
\[
                D_*\le C(D_*/L+|\Delta Y_j|).
\]
Absorbing the first term gives an injective replacement on the fiber whose **inverse** is Lipschitz with a constant independent of \(L\). Thus the initial three-dimensional fiber volume is at most a constant times its image volume. This follows by covering the image by cubes and bounding the diameter of each inverse piece. Fubini successively bounds the old volume by a fixed constant times the new volume. In particular, no independence of the individual contact events and no uniform forward derivative estimate are required.

There is one remaining position \(Z_*\) and a remaining velocity. Put \(P_i=U_i-U_{\rm all}\) for exterior labels. These velocities, the internal relative velocities and the total velocity are independent linear coordinates with constant Jacobian, since the total determines the velocity of \(D_0\). In physical units, after subtracting total center angular momentum, the angular bound from compact initial data is
\[
           \left|J_{\rm int}+\sum_{i\notin D_0} m_i Z_i\times P_i\right|
                                  \le C V ,                         \tag{65}
\]
where \(J_{\rm int}\) is the scaled angular momentum internal to \(D_0\). This follows by using \(Q_{D_0}\) as origin and zero total relative momentum. In a fiber fixing all records and velocities, the already replaced \(Z_i\) have diameter \(O(1)\) by (64) since \(D_*\lesssim L\). Consequently the remaining \(Z_*\times P_*\) lies in a ball of radius \(CV\) with arbitrary center. For fixed \(P_*\) its position costs at most
\[
                         C L\min(L^2,V^2/|P_*|^2).
\]
Integrating over \(|P_*|\lesssim1\) costs \(C L^3\min(1,V^2/L^2)\). This bound is independent of the shift. The remaining bounded velocities and the \(p\) recorded vectors cost \(O(1)\). This integration takes place after the conditional volume replacements, so variation of the records with velocity causes no problem.

The total physical center variables have bounded volume. Each relative position and velocity pair contributes a change-of-units factor \(V^{-3}\). The two internal joins in the starting triple thus cost \(O(V^{-6})\). Including the \(O(L^p)\) choices of tick counts and the finite choices of delays, the physical volume at a grid time is bounded by
\[
            C V^{-6} (L/V^3)^p
                   (L/V)^3\min(1,V^2/L^2).                         \tag{66}
\]
Since \(L\lesssim V^3\), the middle factor is bounded and the last two factors together are \(O(V^2)\). The regular flow preserves Lebesgue volume as in [Phase volume](PhaseVolume.md), §2. There are \(O(V^3)\) grid times in the bounded time horizon. The bound for the initial measure at fixed dyadic \(V,L\) is therefore \(O(V^{-1})\). The dyadic \(L\) sum costs \(O(1+\log V)\). Summing over dyadic \(V\) and applying the first Borel–Cantelli lemma proves the claim. A countable exhaustion covers all choices of bounds and regular compact sets.

## 6. Limit of the conclusion

The count works because every new encounter consumes a fresh three-dimensional initial position and costs only \(O(L)\) possible tick indices. The proof does not show that singular histories must contain this many encounters with distinct exterior bodies. Repeated returns to a previous body, very different flight scales, long three-body interactions, and nearly radial or degenerating binaries all require further arguments. Even with a single such obstruction, (64) for the needed variables is not automatic. The safest first independent test is \(n=6\), two consecutive new targets in one direction, with the binary allowed to change after the first arrival.
