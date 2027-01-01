# From the comparison energy to transport

Read with [the result and its assumptions](TorusMoving.md). Notation is local to each section.

## Propagation for a moving pair of atlas data

Import `TorusMovingFlow`. All new public results live in `ADM.Quantum.Motion.Moving`.
The proof applies to smooth Hamiltonian trajectories with arbitrary Fourier
content. No spatial cutoff, zero-mode ansatz or classical charge condition is
used to construct the comparison observable.

### The comparison

`Segment u a T ε γ` records Hamilton's equations in the atlas ball on
\((-\varepsilon,\varepsilon)\), smoothness there, and the scale law
\((\gamma(t))_1=s+t\). It requires \(0\le T\le a\), \(T<\varepsilon\)
and \(\|(\gamma(t))_2\|\le a/4\) on the closed observation interval.
`positive_segment` gives a positive observation time from strict smallness at
launch and the open-interval hypotheses.

For a weak chart input \(y\), put \(z=\mathrm{extendPath}(T,\varepsilon,\gamma)(y_1-s)\)
and write \(W\) for `weaken`. The observable `detector u T ε γ` is
\[
 e(y)=e^{-y_1}\big[H_w(y)-H_w(Wz)-DH_w(Wz)[y-Wz]\big]
       +\mathrm{shearGap}(y,z).
\]
The smooth cutoff is the identity on a neighborhood of the entire observation
interval and takes values in the open lifetime at every time.
`Segment.ext_inside` uses the original Hamiltonian path to keep the reference
in the atlas ball even outside the observation interval. It need not remain in
the smaller observation window there.

`q.detector_at ht hs` identifies \(e(Wd)\) with `energy u d (γ t)` whenever
\(|t|\le T\) and \(d_1=s+t\). `q.detector_smooth w hd` proves twice continuous
differentiability at every point of the weak compact chart, and `q.range w`
gives a uniform upper bound \(D/\exp(1)\) with \(D\ge1\).

For \(v_1=0\), `q.spatial_jet_at w hd ht hs hv` gives
\[
 De(Wd)[Wv]=e^{-d_1}(DH(d)[v]-DH(\gamma(t))[v])
             +\sum_j\mathrm{gapRate}_j(d,\gamma(t),v,0).
\]
For pure wave directions, `q.wave_jet_at` removes the last sum. The corresponding
`q.spatial_jet` and `q.wave_jet` use the extended reference throughout the
window. `q.regular w` proves `RegularError`. The first Hamiltonian slope uses
`clock_rapid`. For the reference slope, `wave_control` identifies each
unit-mode test, up to sign and the known clock factor, with a Fourier
coefficient of the original path velocity. The velocity is bounded on the
compact range of the cutoff times. This avoids assuming a uniform bound on
the norms of unit-mode variations in the exponential chart.

### Inputs to the quantum conclusion

For `q : Segment u a T ε γ` and a clipping window `w : Window u a`,
`q.path w hk hC` proves `StrongPath` when \(1\le K\) and `hC` provides
`Control u d z K` for every pair in the strong window with the same scale.
The slot estimates come from `TorusMovingTail`, with a separate constant
for each Fourier label. The second input to `q.propagation w hk hC h9 β ρ` is

`∃ D > 0, ∃ C ≥ 0, BoundNine T D C w (detector u T ε γ)`.

This pointwise classical transport inequality is a separate obligation.
No time-derivative estimate for the moving cost is assumed inside the proof of
`RegularError` or `StrongPath`.

One orbit-minimized detector family works for every neutral input family
localized at `Motion.label β ρ γ 0`. The resulting `Propagates` includes
norm-one evolution at positive Planck scale, selection, convergence of
continuous invariant readouts on the state, and uniform convergence on the
whole closed time interval of bounded continuous Husimi tests to the
translation-orbit average. `q.husimi` extracts the last statement directly.
A noninvariant test can have a nontrivial orbit average.

* `q.prepared` uses vacuum initial data to give an initialized family of
  projected coherent packets.
* `q.particles` gives a localized family of finite-excitation neutral states
  for arbitrary initial labels. This uses product-topology localization,
  which permits charge to escape to high frequencies.

### What an initial frequency budget adds

`BudgetLaunch` requires one and the same neutral family to be localized,
to obey the launch budget, and to propagate. At widths matched at launch,
`q.launch_threshold` says such a family exists exactly for
\[
 B\ \ge\ \mathrm{freeAt}(\gamma(0))+\|\mathrm{charge}_u(\gamma(t))\|_2
 \qquad (|t|\le T).
\]
The budget is a limsup bound on the initial scaled mean linear-frequency
occupation, tested on all finite partial sums. It is not a bound on the
evolved occupations or a measurement of the nonlinear Hamiltonian.
The proof combines `Packet.Cost.instant_threshold`, charge conservation and
propagation for every localized launch. `q.launch_vacuum_iff` identifies
the zero-excess budget with the full vacuum constraints on any chosen
observation slice.

The necessary direction is independent of the transport inequality.
`q.einstein_of_budget` needs only the given smooth Hamiltonian segment and
an initial localized family at the zero-excess budget. It proves, for every
normalized atlas gauge on the original open interval, at every spatial point
and for every tangent pair,
\[
 \mathrm{Ric}=\frac{3c^2}{16}\,g.
\]
This uses the exact preparation threshold and the checked classical Noether
and Einstein propagation theorem. The classical Hamiltonian path is an input.
The argument does not reconstruct a metric from an arbitrary quantum state.

## Transport at fixed atlas displacement

`ADM.Quantum.Motion.Moving.Segment.along` in `TorusMovingAlong` differentiates
\[
 h\longmapsto\mathrm{energy}_u(d+\gamma(t+h)-\gamma(t),\gamma(t+h))
\]
at zero for \(d\) in the strong window, \(d_1=s+t\) and \(|t|\le T\).
The exact derivative is
\[
 \partial_t e(Wd)
 +\mathrm{plainDar}(\mathrm{energyJet}(e,Wd),\mathrm{clockJet}_u(\gamma(t))),
\]
where \(W\) is the weakening map and \(e\) is `detector u T ε γ`.

Hamilton's equations supply the shear and Fourier projections of the velocity.
`TangentChart.action` sums them against the weak derivative. The scale velocity
is one. The smooth time extension agrees with the original reference on a
neighborhood of each observation time, so this is a two-sided derivative
even at both endpoints.

`Segment.step_bound` uses the mean-value estimate on the larger closed interval
of radius \((T+\varepsilon)/2\). The same constant \(C\ge1\) controls
\(\|\gamma(t+h)-\gamma(t)\|\le C|h|\) for sufficiently small \(h\) at
every observation time.

## One stored coordinate in the moving comparison

In `ADM.Quantum.Motion.Moving`, `storedQ i k` and `storedP i k` step along one bounded sequence coordinate. The physical standing-wave amplitude of a step of size \(r\) is \(r e_i\), where \(e_i\) is the atlas envelope. Both vectors have chart norm at most one. The existing `Motion.shearQ` and `Motion.shearP` satisfy the same bound.

Writing \(K_i\) for the frequency and \(S(v)=\mathrm{strength}(d+r v,d)\), the four `_exact` theorems give

\[
S(Q_{ik})=|r|e_i(1+K_i+K_i^2),\qquad S(P_{ik})=|r|e_i,\qquad
S(Q_j^{\rm shear})=S(P_j^{\rm shear})=|r|.
\]

The TT Hessian norm follows from the full two-index Parseval identity on one wave. The shear tensors have unit averaged norm and vanish under spatial differentiation. The four `_strength` inequalities use \(K_i\ge 1\) to bound either wave cost by \(3|r|K_i^2e_i\). These estimates hold at arbitrary chart inputs. Applying them to an energy estimate still requires that estimate's neighborhood hypotheses.

## Detector slopes along a moving segment

`ADM.Quantum.Motion.Moving.Segment.slope` uses the window and smooth segment on radius \(a\), and a same-scale estimate \(0\le E(d,z)\le K\,\mathrm{strength}(d,z)^2\) on radius \(2a\). The larger radius permits steps of either sign of size at most \(a\) from any point of the original domain. The comparison point is \(z=\gamma(t)\). No additional coercivity hypothesis is needed.

For a spatial step \(v\) with stored norm at most one, the exact increment is
\[
E(d+rv,z)=E(d,z)+r L(v)+E(d+rv,d)
\]
where \(L\) is the detector jet evaluated after weakening. If the step costs at most \(|r|B\), evaluating both signs gives \(r|L(v)|\le E(d,z)+K r^2 B^2\) for \(0<r\le a\).

For each shear use \(B=1\), \(1\le D\) a uniform bound on the energy, and \(r=(a/D)\sqrt E\). At zero energy, the bound for all positive steps forces the slope to vanish. Summing the two shear directions gives a bound proportional to \(\sqrt E\).

For each wave use \(r=a\) and \(B=3 K_i^2 e_i\), with mode frequency \(K_i\) and envelope \(e_i\). The two real phases and both conjugate directions contribute to \(e_i\,\mathrm{magBand}(L,i)\), bounded by \(C(E+K_i^4e_i^2)\). This is a blockwise estimate on the chart. It leaves the energy comparison on the doubled domain as an explicit input.

## Active wave and shear estimates

Import `TorusMovingActive`. The module imports `TorusMovingTail` and `TorusOrbitBoundDefect` and exports the following two theorems in `ADM.Quantum.Motion.Moving`.

```lean
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window domain)
open LatticeCharge (Site)
variable {s c a K : ℝ} {u : Atlas s c}

theorem active_weight (w : Window u a) (hk : 1 ≤ K)
    (hC : ∀ d ∈ domain s a, ∀ z ∈ domain s a, d.1 = z.1 → Control u d z K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ d ∈ domain s a, ∀ z ∈ domain s a, d.1 = z.1 →
      ∀ i : Site, a/16 ≤ Osgood.jointGap d z (.inr i) →
        (LatticeAtlas.envelope (LatticeCharge.idx i 0))^2 ≤
          C * TensorForm.K (LatticeCharge.idx i 0)^2 * energy u d z

theorem active_shear (w : Window u a) (hk : 1 ≤ K)
    (hC : ∀ d ∈ domain s a, ∀ z ∈ domain s a, d.1 = z.1 → Control u d z K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ d ∈ domain s a, ∀ z ∈ domain s a, d.1 = z.1 →
      ∀ g : Fin 5, a/16 ≤ Osgood.jointGap d z (.inl g) → 1 ≤ C * energy u d z
```

With `B` from `weighted_slot_bounds`, the wave constant is `max K (8*B / (a/16)^2)`. The shear constant is `max K (4*K / (a/16)^2)` by `Control.shear_slot`.

## Cancellation in the clipped Hamiltonian bracket

Import `TorusMovingSkew`, namespace `ADM.Quantum.Motion.Moving`. Let \(\gamma\) be a `Segment` in the atlas window and fix \(d\) in the chart domain with \(r=d_1=s+t,\ |t|\le T\). Set \(z=\gamma(t)\), \(E=\mathrm{energy}(u,d,z)\), \(L=\mathrm{energyJet}(\mathrm{detector},\mathrm{weaken}(d))\), and \(K_d=(-4/c)D H(d)\). The two raw slot vectors \(x,p\) are arbitrary.

`Segment.skew_wave` proves that the contribution with \(K_d\) equals the one with \(K_z\) at every wave site. On every clipped wave direction \(v\), the identity `wave_jet_at` reads
\[
 L(v)=e^{-r}(D H(d)-D H(z))(v).
\]
The alternating product therefore cancels separately for each quadrature. This proves equality of the two series by equality of summands. No finite-support restriction or exchange of infinite sums enters the argument. Summability for uses as convergent brackets is a separate regularity result.

Let \(Q_j,P_j\) be the unit shear directions, \(q_j,p_j\) the shear coordinate differences, and \(J_j\) the product of the two scalar clip derivatives. The shear part of `spatial_jet_at` adds \(2q_j,2p_j\) to the respective derivatives of the normalized Hamiltonian gap. `Segment.skew_shear` and `Segment.skew_eq` give the signed residual
\[
 \mathrm{fullDar}(L,K_d)-\mathrm{fullDar}(L,K_z)
 =(-4/c)e^r\sum_{j=1}^{5} J_j(2q_j L(P_j)-2p_j L(Q_j)).
\]
If `Control u d z B` holds with \(B\ge1\), then \(\sum_j(q_j^2+p_j^2)\le BE\) and \(E\ge0\). Assuming also \(\mathrm{magBand}(L,j)\le B\sqrt E\) at the five shear bands, `Segment.skew` bounds the absolute residual by \(CE\) with
\[
 C=\max\{1,\ 10\,|{-4/c}|\,e^{s+a}J^2 B^2\}
\]
for a uniform scalar clip derivative bound \(J\). The proof uses no wave-band estimate. The shear derivative bound is an input to this step.

## Clipping error for a pair of differentials

`ADM.Quantum.Motion.Moving.clip_difference` in `TorusMovingClip` bounds
\[
  |\mathrm{fullDar}(a,x,p,L,M)-\mathrm{plainDar}(L,M)| \le C E
\]
uniformly in the raw coordinates and both differentials. For a common
clipping derivative bound \(J\), one can take \(C=1+48J^2BV\).

The reference coordinates lie in the inner quarter. Where the joint gap is
below \(a/16\), the two forms agree on that band. Elsewhere, the two absolute
bounds from `ClipBound.dar_all` cost \(8J^2\) times the product of the band
magnitudes. The assumed active-band estimate on \(L\) makes this at most
\(8J^2BE\) times a weight. The weight is \(V\) on each of five shear bands,
and \(K_i^6\,\mathrm{magBand}_i(M)/\mathrm{envelope}_i\) on a wave site.
The wave weights sum to at most \(V\).

This proves absolute summability of the wave differences. Adding the
assumed summable unclipped Darboux series proves summability of the clipped
one. No separate decay assumption on \(L\) is used.

## Infinite-support reference velocities

`TorusMovingWidthBase` and `TorusMovingWidth` work in
`ADM.Quantum.Motion.Moving`. The assumptions are on a moving Hamiltonian
segment `q : Segment u a T ε γ`. Wave support may be infinite.

For each standing coordinate \(j\) write \(K_j\) for its frequency and
\(e_j>0\) for its chart envelope. Let
\(v_j=(|\dot Q_j|+|\dot P_j|)/e_j\), where the numerator uses physical
Fourier coefficients. This is exactly `storedRate (deriv γ t) j`.

* `q.speed_eq` derives the speed summand at a site from the Hamilton
  equations. It is \(K^6(v_0+v_1)\) for its two standing coordinates.
* `q.speed_iff` proves that a uniform bound on the sums of these terms on
  \([-T,T]\) is necessary and sufficient for `∃ V, Speed u T γ V`. The
  five homogeneous pairs have a uniform bound by continuity on this interval.
* `q.speed_of_majorant` accepts a summable majorant of \(K_j^6v_j\) on
  the full polarized lattice. `q.speed_of_ten` suffices when \(K_j^{10}v_j\)
  is uniformly bounded, using the existing summability of \(K_j^{-4}\).
* `q.speed_of_width` applies directly when
  \(|\dot Q_j|+|\dot P_j|\le C e_j \exp(-δK_j)\) with fixed \(C,δ>0\).
  The bound on \(K_j^{10}v_j\) is \(C\,10!/δ^{10}\).

The width hypothesis concerns velocities throughout the interval. Smoothness
in the original chart alone gives no such estimate here. This criterion
leaves existence and extra decay of a specific reference path to the
classical evolution argument.

## Classical uniqueness in the moving window

Import `TorusMovingUnique` and open `ADM.Quantum.Motion.Moving`.
For `hb : LocalBounds u a K C` and smooth segments `q`, `q'` on the same
closed interval, `q.unique hb q' h₀ t ht` propagates equality at zero to
every \(|t|\le T\). Their open existence intervals can differ.

Write \(E(t)=\mathrm{energy}(u,\eta(t),\gamma(t))\) with \(\gamma\) the smooth
reference. `q.compare_on hb` gives constants \(D>0,\ P\ge0\), independent
of the comparison path \(\eta\), with

\[
0\le E(t)\le D\,\bigl(E(0)/D\bigr)^{\exp(-P R)}
\qquad (|t|\le R\le T).
\]

The upper bound is `Osgood.bound D P R`. Nonnegativity follows from
`hb.control`. The specializations `q.compare hb` and `q.compare_weak hb`
use \(R=|t|\). The constants may depend on the smooth reference.

The weak version `q.unique_weak` asks for `WeakPath` on the comparison
side. This path stays in the same chart window on the same scale slices.
Every continuous linear reading of its weakened coordinates must have a
scalar derivative at each observation time. Its Hamilton equation is
required only when the paired mode series converges. The proof obtains
convergence for the differential of the moving detector from `q.regular`.
Banach–Steinhaus bounds the comparison path’s difference quotients in the
weakened norm using the scalar derivatives. This gives the detector chain rule
without a norm derivative of the comparison path. `q.weak_path` verifies
these tests for every smooth segment.

The material estimate acts on both arguments with the reference velocity.
The antisymmetric bracket at the origin of the clipping maps then replaces
the first velocity by the comparison velocity. The remaining shear error
is linear in the relative energy. The resulting scalar derivative is
measurable and bounded, so exact Osgood comparison applies in either
direction. Zero energy identifies all the chart coordinates.

No spectral support, `Speed`, neutrality or absolute velocity-sum
hypothesis enters this classical result. It does not prove existence of
smooth segments or uniqueness between two arbitrary weak solutions.
