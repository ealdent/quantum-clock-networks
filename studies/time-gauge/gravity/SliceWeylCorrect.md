# A single neutral encoding that works through every polynomial time

The [six-graviton experiment](SliceWeylCrossover.md) loses contrast when observation time becomes comparable to carrier momentum. Is this a universal energy–duration bound on translation-invariant clocks? **No.** In the same free massless theory, moving additional pairs between two sets of momenta can cancel the timing error to any prescribed order. Every occupied mode has positive energy. Cancellation occurs in the difference between energies of two preparations.

## What the Lean theorems give

Set \(D_R=R^2\) for positive integer \(R\). There is one sequence of complex-linear isometries \(J_R\) from the entire radiative Hilbert space to its neutral sector, with one real number \(F_R\) per isometry. Write \(U_t\) for the free group in conformal time. For every **fixed** input energy ceiling \(B\) and every pair of natural numbers \(n,k\), for all sufficiently large \(R\) the following hold simultaneously.

* If \(v\) has energy support below or at \(B\), then \(J_Rv\) has energy support below or at \(D_R\). The ceiling includes all reference quanta.
* Uniformly for all such \(v\) and all \(|t|\le D_R^n\),
\[
 \left\|U_tJ_Rv-e^{-iF_Rt}J_R U_tv\right\|
 \le D_R^{-k}\|v\|.
\]

See [`reference`](SliceWeylCorrectPlan.lean) and [`cost` and `accuracy`](SliceWeylCorrectSchedule.lean) in `ADM.Slice.Tidal.Fock.Reserve.Diagonal`. The threshold can depend on \(B,n,k\). The sequence is the same for every choice. The scale \(R\) indexes this sequence and is not the number of particles.


[`strong`](SliceWeylCorrect.lean) gives convergence to zero over the same time horizons for **each fixed vector** of the full radiative Hilbert space, even when its energy expectation is infinite. This uses the uniform bound \(2\|v\|\) on the discrepancy and approximation by finitely many occupations. There is no rate for arbitrary high-frequency tails. A common phase is operationally irrelevant for measurements on this code. For instance, two unit vectors within \(b\) up to phase give expectations of any contraction differing by at most \(2b\), by adding and subtracting the mixed matrix element.

## How whole quanta cancel the frequency error

The original [six-wave map](SliceWeylReserve.md) at fixed input momentum \(P\) adds \(6R+\sum_j g_R(P_j)\) once \(R\) exceeds the input width and total charge width. Here
\[
   g_R(p)=\sqrt{R^2+p^2}-R.
\]
Fix an order \(m\) and a finite set \(S\) of possible charges. With \(q=2(m+1)!\), the [integer interpolation lemma](SliceWeylExtrapolate.md) produces signed integers \(c_i\) satisfying
\[
 \sum_{i=1}^m 2 c_i (i/q)^a=1\qquad (1\le a\le m).
\]
The scale \(L_i=(q/i)R\) is an integer. The identity \(2Rg_R=p^2-g_R^2\) permits repeated cancellation without using an asymptotic series outside its range. The [remainder bound](SliceWeylExtrapolateTail.md) is
\[
 \left|g_R(p)-2\sum_{i=1}^m c_i g_{L_i}(p)\right|
 \le R^{-m-1}\left(1+2\sum_{i=1}^m |c_i|\right)|p|^{m+2}.
\]


For each \(D\in S\), component \(j\), and index \(i\), prepare \(|c_i|\) groups of four gravitons. Each group has zero momentum and can have energy \(4L_i\) or \(4L_i+2g_{L_i}(D_j)\). Initially tilt the groups for positive \(c_i\), leaving the others straight. This sets a common baseline. In the state with charge \(P\in S\), reverse the selection for \(D=P\) only. The [groups](SliceWeylPad.md) introduce precisely the signed correction in the formula above. All labels use the original two polarizations. There are no negative particle numbers.

The full encoding also handles input charges outside \(S\), which retain the original six-wave timing error. For large input momenta the construction raises the starting carrier scale as in the six-wave map. Every added momentum has a component of magnitude strictly larger than all the input components. The number of added particles is independent of the input. Consequently removing that many labels of greatest width recovers the input even if many labels coincide. [`correct_injective`](SliceWeylCorrectBase.lean) formalizes this by comparing the two possible thresholds under a supposed collision. [`scheme`](SliceWeylCorrectEnergy.lean) supplies the [operator interface](SliceWeylLift.md) on the whole space.

## Resources and order of limits

With fixed \(S,m\), the extra number of quanta is constant. At a fixed energy cutoff \(B\), choose \(S\) to include every charge there. [`linear_cost` and `polynomial_time`](SliceWeylCorrectBand.lean) give output energies at most \(C R\) eventually, and norm error \(o(R^{-k})\) on the input unit ball for \(|t|\le R^n\) at order \(m=n+k\). The constant \(C\) can grow very rapidly with \(B\) and \(m\).


[`stage`](SliceWeylCorrectSelect.lean) uses a diagonal argument. For each stage \(j\), include the band through \(j\) and the first \(j\) labels of a countable enumeration. Test order \(4j\) on this finite set, requiring actual output energy \(\le R^2\) and residual frequency error \(\le R^{-4j}\). For every fixed \(j\) both tests eventually pass. The greatest passing \(j\le R\) therefore tends to infinity. The enumeration covers formal labels with zero modes so the construction also proves the frequency limit required by the operator interface on those labels. Physical states still exclude them.

This proves an existence statement in a free theory. The diagonal choice is noncomputable and does not quantify preparation difficulty. Particle count, reference complexity and resolution of the preparation are allowed to grow. Only finite, fixed words of unbounded fields on fixed core vectors inherit the compact-time comparison from the operator theorem. The longer time estimates above concern **state evolution**. They do not extend the physical de Sitter chart, remove the [exact spectral obstruction](SliceWeylEscape.md), or bound nonlinear effects.
