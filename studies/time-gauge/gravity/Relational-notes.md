# Physical clock readings after imposing the constraint

A pure gauge orbit cannot by itself be observed. If the kinematic projections
\(E_t=V_t E_0 V_{-t}\) descend through a reduction satisfying
\(\eta V_s=\eta\), their descended actions all agree (`Relational.frozen`).
For the affine constraints of `Lengths.Space`, a finite-rank projection
descends exactly when its entire range reduces to zero (`descends_iff`).

Instead, choose a test in the affirmative subspace at one reading. Carry it
by the existing horizontal rule, which requires its derivative to have zero
component in the current affirmative subspace. Reduce **that vector** at
each reading. Two horizontal descriptions agreeing on the initial test
agree throughout (`Frame.same`, `Continuum.frame_independent`).

## What finite rank permits

[Relational.lean](Relational.lean) and [RelationalTime.lean](RelationalTime.lean)
construct normalized effects, including a failure outcome. For a represented
state satisfying the earlier `Bare.Tells` hypotheses, one fixed test has
strictly smaller probability at every sufficiently close nonzero reading.
Success is positive and independent of the reading. Yet for any tolerance
there are arbitrarily late shifts that fool **all** conditional tests
simultaneously at all starting readings for that clock (`uniform_recurrence`).
The reduced amplitude and effect distances cannot fit the full real line.

## A vacuum model that escapes recurrence

Use the [Bianchi I minisuperspace](https://link.springer.com/article/10.1140/epjc/s10052-019-7193-6)
kinetic constraint with anisotropy momenta \(x\in\mathbb R^2\), log-volume
momentum \(p\), and log lapse \(z\). Choose the positive momentum branch
and the reduced \(L^2(d^2x)\) inner product. On continuous compactly
supported test functions, [RelationalLapse.lean](RelationalLapse.lean) proves

\[
 C=e^z(|x|^2-p^2),\qquad
 (\eta d)(x)=\int e^{-z/2} d(x,|x|,z)\,dz,\qquad
 \eta V_s=\eta,\qquad \eta U_r=e^{r/2}\eta .
\]

Here \(V_s=e^{-isC}\) and \(U_r\) translates log lapse. The scalar cancels in
normalized probabilities. [RelationalPacket.lean](RelationalPacket.lean)
proves every physical test wave has a product representative \(v(x)g(p,z)\)
with normalized clock packet \(g\). One packet covers a fixed bounded band.

[RelationalContinuum.lean](RelationalContinuum.lean) verifies the infinite-rank
clock projection and derives its horizontal transport. Reduction gives

\[
 z_t(x)=e^{it(A|x|^2+B)} z_0(x),\qquad z_0=\eta(vg),\quad
 A=\langle e^z\rangle_g>0,\quad B=-\langle e^zp^2\rangle_g .
\]

For \(z_0\ne0\), let \(Q_t\) project onto its transported physical ray.
[RelationalKasner.lean](RelationalKasner.lean) proves weak decay, strict
distinction at every pair of different readings and an affine calibration
of the **unlabelled set** of projections. [RelationalTransition.lean](RelationalTransition.lean)
gives the measurable distance
\(\|Q_s-Q_t\|=\sqrt{1-\|Q_t z_s\|^2/\|z_s\|^2}\).
It survives isometric completion. Uniqueness is among `Pace.Fits`
calibrations, up to origin, scale and direction.

These are binary experiments at specified settings. They supply no
normalized distribution over all readings. The clock family, horizontal
rule, branch, lapse convention and physical inner product are inputs.
Uniqueness under general [constraint rescalings](https://arxiv.org/abs/1107.1092)
remains open here. This is a homogeneous truncation with a lapse symmetry.
It does not implement local spatial diffeomorphisms or the full gravitational
constraint algebra. For the wider relational framework see
[Höhn, Smith and Lock](https://arxiv.org/abs/1912.00033).
