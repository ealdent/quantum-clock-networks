# An exact vacuum family with a directional curvature defect

Import `GowdyDefect`. The namespace is `ADM.Gowdy.Defect`. The main entry points are `prescribed`, `backreaction` and `spacetime_source`.

For every prescribed charge per radian \(q>0\), there is a sequence of periodic polarized Gowdy vacuum metrics with zero total angular momentum, a fixed low harmonic of charge \(2\pi q\), and a compensating harmonic of frequency \(k=n+2\). The compensator costs precisely \(q\) in spatially averaged reduced energy at \(t=1\). This is the least possible cost for a compensator with that charge. The metrics and inverses converge locally uniformly for \(t>0\). The limit has

\[
  \operatorname{Ric}(g_\infty) = G(g_\infty)
    = \frac{q}{2t}\,(dt-dx)\otimes(dt-dx).
\]

The same tensor arises as a weak quadratic expression in **first derivatives of the four-metric perturbations**. No matter field has been added to any member of the sequence.

## Normalization and exact solutions

The inherited chart fixes \((t,x,y,z)\) in this order, \(x\) of period \(2\pi\), the orbit area \(t>0\), and

\[
  g=\operatorname{diag}(-e^{\gamma-\phi},e^{\gamma-\phi},
                  t^2e^{-\phi},e^\phi).
\]

Here \(\phi=\log g_{zz}\) is the dynamical gravitational polarization. The imported `GowdyGeometry` derives the vacuum reduction using the coordinate Levi-Civita and Ricci definitions. We use the reduced densities
\[
 E(F)=\tfrac t2(F_t^2+F_x^2),\qquad \Pi(F)=tF_t F_x,\qquad
 \gamma_t=E(\phi),\quad \gamma_x=\Pi(\phi).
\]
`charge` integrates \(\Pi\) over a period, and `total (energy F) t 0` integrates \(E\). Both integrals are unnormalized in Lean.

Choose \(A=\sqrt{2q}\), so \(J(A)=A^2/2=q\). At \(t=1\) prescribe
\[
 (F,F_t)=(A\sin x,A\cos x),\qquad
 (H_k,(H_k)_t)=(A\sin(kx)/k,-A\cos(kx)).
\]
Each coefficient is evolved by the existing exact mode equation \(Q_t=P/t,\ P_t=-k^2tQ\). These are counterpropagating data. The time-dependent wave equation need not preserve a single characteristic branch exactly. The mixed term in the second field is essential. Writing \(p=tF_t,\ r=t(H_k)_t\), we take
\[
 \phi_n=F+H_k,\qquad
 \gamma_n=G_F+G_{H_k}+
 \frac{k^2pH_k+p_x(H_k)_x-rF-r_xF_x}{k^2-1}.
\]
`Pair.cross_t` and `Pair.cross_x` prove that the last summand supplies both mixed constraints. The one-mode choice `Pair.gamma_eq` fixes the additive constants by
\[
 G_U=\frac{P_c^2+P_s^2+k^2t^2(Q_c^2+Q_s^2)}4
      +\frac{tU_t U}{2}+\text{mean flux}\,x .
\]
The slopes are \(q\) and \(-q\), and the mixed term is periodic. Neither individual slope needs to vanish. `vacuum` and `toroidal` prove the full nonlinear vacuum equation and metric periodicity. `curved` gives a point of nonzero Riemann curvature on every positive-time slice for \(A\ne0\).

The individual charges are \(\pm2\pi q\) at all times and the total charge vanishes (`low_charge`, `high_charge`, `neutral`). At \(t=1\) the low and high fields separately saturate \(E\ge|\Pi|\), and the mixed energy vanishes pointwise. Thus their averaged costs are \(q\) each, and the total is \(2q\). `optimal` compares the compensator against **every regular field** with the required opposite charge at that slice. It does not minimize a nonlinear spacetime mass functional. `escaping_energy` also proves that the compensator's integrated cost tends to \(2\pi q\) uniformly on every compact positive time interval.

## What converges

The exact scaled transfer bounds from `GowdyUVRaw` control the two quadratures of \(t((H_k)_t+(H_k)_x)\). They tend to zero while \(kH_k,(H_k)_t,(H_k)_x\) remain locally bounded. The one-mode level obeys
\[
 \mathrm{level}(H_k)-tq=
  \tfrac14\big[(P_c+kt Q_s)^2+(P_s-kt Q_c)^2\big].
\]
The periodic mixed primitive tends to zero. Consequently the limiting fields are
\[
 \phi_\infty=F,\qquad \gamma_\infty=G_F+q(t-x).
\]
The linear term cancels exactly the nonzero jump of \(G_F\). `metric_uniform` and `inverse_uniform` cover all components on all compact subsets of \(t>0\), and `metric_gradient_bound` gives a uniform bound for each first derivative on each such compact set. `no_C1` exhibits the failure of derivative convergence at \((1,0)\), where \(\partial_x g_{zz}^{(n)}=2A\) but \(\partial_x g_{zz}^{(\infty)}=A\).

`Weak` means convergence after integration in \(x\) on every finite interval against any real \(C^1\) test \(w(t,x)\), even with the observation time moving to any \(t>0\). `Weak.uniform` upgrades this to uniformity on compact positive time intervals. `Weak.spacetime` gives the corresponding double integrals over arbitrary rectangles in the chart with measure \(dt\,dx\). Boundary terms are retained, so tests need no endpoint vanishing. Smooth measure factors may be included in the weight. These statements concern the symmetry-reduced coordinates.

`weak_high_flux` follows by spatial integration by parts on the converging one-mode primitive. `outgoing_uniform` then makes \(E(H_k)+\Pi(H_k)\) vanish in the limit. `weak_high_energy`, `weak_energy` and `weak_flux` give
\[
  (E(H_k),\Pi(H_k))\rightharpoonup(q,-q),\qquad
  (E(\phi_n),\Pi(\phi_n))\rightharpoonup(E(F)+q,\Pi(F)-q).
\]
`weak_partial` gives the first derivative limit for \(\phi_n\), while `einstein_defect` identifies
\[
  \tfrac12(\partial_i\phi_n\,\partial_j\phi_n-
       \partial_i F\,\partial_j F)\rightharpoonup G_{ij}(g_\infty)
\]
for every pair of spacetime indices. `effective_ricci` computes the Ricci tensor separately from the limit metric. `null` and `trace_zero` verify the null and trace conditions. The negative mixed component corresponds to propagation in the positive \(x\) direction with increasing \(t\).

## Independent four-metric check

In the fixed chart let \(D_i^{(n)}=g_\infty^{-1}(\partial_i g_n-\partial_i g_\infty)\). These matrices are diagonal. `relative` is their diagonal, `tracePair` implements the trace-reversed product, and `source` is
\[
 S_{ij}^{(n)}=\tfrac14\left[
 \operatorname{tr}(D_i^{(n)}D_j^{(n)})-
 \tfrac12\operatorname{tr}D_i^{(n)}\operatorname{tr}D_j^{(n)}\right].
\]
Replacing \(g_\infty^{-1}\partial_i g_n\) by \(g_n^{-1}\partial_i g_n\) makes an error tending locally uniformly to zero by the metric and derivative bounds. The leading diagonal then reads \((B_i,B_i,-\partial_i H_k,\partial_i H_k)\) with \(B_i=\partial_i(\gamma_n-\gamma_\infty-H_k)\). The trace-reversed product cancels the entire \(B_i\) dependence. `lead_cancellation` and `source_error` establish the identity and error estimate. `backreaction` proves \(S_{ij}^{(n)}\rightharpoonup G_{ij}(g_\infty)\), and `spacetime_source` spells out the integral and normalization.

Thus \(G(g_n)=0\) exactly for each member even though \(G(g_\infty)\ne0\). The weak limit above concerns a quadratic derivative expression, and the curvature computation shows why applying the Einstein operator to the limit gives a different answer. The calculation is in the specified Gowdy chart. It makes no general claim of gauge independence for the finite-frequency expression. The displayed tensor is in geometric units. Under \(G=8\pi G_{\mathrm N}T\), the inferred physical stress is the displayed tensor divided by \(8\pi G_{\mathrm N}\).

This gives a classical Einstein realization of the minimum-cost momentum mechanism with one inhomogeneous direction. Relating the sequence to specific quantum states, deriving quantum evolution, handling general \(3+1\) backgrounds, and controlling \(t=0\) are separate questions.

## Relation to earlier work

The appearance of a non-vacuum limit from vacuum gravitational waves is an established phenomenon. [Green and Wald, section III and (3.12)](https://arxiv.org/pdf/1304.2318#page=10) give a polarized Gowdy family with a homogeneous limiting metric and only diagonal entries in the effective source. Here a low harmonic persists. Its charge fixes the direction of the compensator and the mixed time-space component of the limiting Einstein tensor. The use of this example is to compute the minimum energy, the curvature and the weak metric-derivative source together in one normalization.

[Huneau and Luk](https://arxiv.org/abs/1706.09501) construct much more general backreaction limits under polarized \(U(1)\) symmetry. [Luk and Rodnianski](https://arxiv.org/abs/2009.08968) treat characteristic limits with null dust. The explicit torus calculation here addresses one compact model. No priority or generality beyond these hypotheses is claimed.

## Verification

The 19 `GowdyDefect*.lean` modules were checked incrementally in Lean 4.24.0 using `-j2 --trust=0 -DwarningAsError=true`. All 61 `#print axioms` checks report only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The root imports all modules. No new assumptions or additional Mathlib overlays were introduced.
