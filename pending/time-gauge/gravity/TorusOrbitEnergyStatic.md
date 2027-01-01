# Quantum propagation on a constant anisotropic torus

Import `TorusOrbitEnergyStaticPropagation` and open
`ADM.Quantum.Osgood`. The scale variable is \(r=s+t\). A static datum
is `staticState r e = (r,(e,0),0)`, with \(e\) any constant traceless
shear in the five real homogeneous coordinates. The shape is fixed and
the physical metric expands. The Hamiltonian and packets still contain
all shear pairs and both polarizations and quadratures of all nonzero
wavevectors.

## Interface and scope

For `u : TorusAtlas.Atlas s c`, the Lean inputs are

- `M : Margin u a e`, consisting of `Window u (3*a)` and
  \(\|e\|\le a/4\). The larger window is used for estimating translated
  rays. The actual clipped quantum Hamiltonian uses `M.window` at a.
- `S : StaticScaling u a e` and `h : StaticBounds u a e L`. Both refer
  solely to the true classical atlas Hamiltonian at the reference shape.
  The separate `TorusStaticBounds` module supplies `Static.geometry` on
  the smaller shear range \(\|e\|\le 1/768000\) under M.
- \(0\le T\le a/2\). The inner interval permits a two-sided estimate
  of the curvature part using the full scale window.
- Any fixed frame `β : ScaleTT.Frame` and `ρ : TorusQuantum.Width`.
  There is no summability or asymptotic restriction on the frame widths.

`static_vacuum` verifies the exact reduced Einstein constraints on all
these reference slices. `staticLabel β ρ e` has entries \(\rho e_j/\sqrt 2\)
on the shears and zero on the waves. `staticLabel_injective` and
`staticLabel_nonzero` show that these data are distinguishable. Every
translation fixes their labels by `staticLabel_turn`. The resulting
orbit law is a point law, by `staticLabel_orbit`.

- `static_propagation β ρ M S h ht ht'` proves `Propagates` with a common
  comparison family for every initialized family satisfying
  `Localized (staticLabel β ρ e) ψ`. This includes uniform detector
  concentration in norm and orbital spectral selection.
- `static_prepared` constructs a family from the exact vacuum data.
  `static_coherent` uses the explicit `staticPacket β ρ e` obtained
  from the normalized projection of the corresponding fixed-displacement
  coherent state. Its labels have finite support.
- `static_husimi` gives, uniformly on \(|t|\le T\), convergence of the
  continuum Husimi law against every bounded continuous real test to its
  value on the given static label. The tests need no translation symmetry.
  For the explicit packet the localization input is `staticPacket_localized`.

These are semiclassical statements for the nonlinear clipped evolution
on the neutral Hilbert space. They imply neither exact localization at a
finite Planck parameter nor propagation along time-dependent shape paths.

## Why this comparison works

Write \(x,p\) for the physical Fourier displacements from the reference
and \(A_r(x,p)\) for `staticHessian u e r x p`, the second differential
of `u.H` on the canonical variation \((0,x,p)\). The clock Hamiltonian
is \((-4/c)\,u.H\). The anisotropic scalar constraint can produce a
second derivative of x inside a shifted momentum square. This allows
four spatial derivatives in the position part of A.

The proof uses `static_formula`
\[
  E=A_r(x,p)+\sum_j k_j^{-16}(|x_j|^2+|p_j|^2),
  \qquad k_j=\max(1,|\mathbf k_j|).
\]
The soft mass terms control every individual slot. Their fast decay
keeps the bracket summable without any diagonality assumption on the
Hessian. `static_path` and `static_regular` give the localization and
differentiability conditions for this detector on the weak chart.

Let \(M(x)=\sum x_j^2\), \(S(x)=\sum|\mathbf k_j|^2x_j^2\) and
\(B(x)=\sum|\mathbf k_j|^4 x_j^2\). The four inequalities in
`StaticBounds` are \(S(x)\le L A_r(x,p)\),
\(A_r(x,0)\le L(M(x)+B(x))\), and
\(M(p)/L\le A_r(0,p)\le L M(p)\). They imply positivity of A and hence
Cauchy–Schwarz, including its null directions. Choose \(D\ge1\) so
that \(E\le D/\exp(1)\) throughout the box and let
\(\ell=\max(1,\log(D/E))\), with \(\ell=1\) at zero.
`static_curve` splits at \(k_j=\ell\). Below the split, the extra
two derivatives cost at most \(\ell^2 S(x)\). Above it, the exponential
envelope leaves a summable bound \(C E/k_j^4\). Consequently

\[
 A_r(0,p)\le 2(A_r(x,p)+A_r(x,0))\le C E\ell^2,\qquad
 y=\sqrt{M(x)+M(p)}\le C\sqrt E\,\ell .
\]

`static_size` proves this estimate and `static_cross` bounds the mixed
Hessian on \((x,p),(0,p)\) by \(CE\ell\). The scaling identity is
\[
 A_{r+t}(x,p)=e^{-t}A_r(x,e^{-t}p)+(e^t-e^{-t})V_r(x).
\]
The separate factors are essential. Pure momentum has weight \(-3\).
At \(t=\pm a/2\), positivity with trial argument \(e^t p\) bounds
\(|V_r(x)|\le A_r(x,p)/(1-e^{-a})\) by `static_curvature_le`.
`static_partial` differentiates the identity, including the mixed term
with coefficient \(-2\). Thus `static_time_bound` costs just \(CE\ell\).

## Nonlinear and quantum steps

`static_remainder` derives, for every \(n\ge0\), the bound
\[
  \left|\nabla_{\rm can}((-4/c)u.H)-
        (-4/c)\,\nabla^2_{\rm can}u.H|_{(e,0)}(x,p)\right|_j
       \le C_n y^{5/4} k_j^{-2n}.
\]
The norm here sums both canonical components and the quadratures of the
site. Stationarity at the center is used. No perturbative estimate of the
nonlinear forces is supplied as a premise.

1. `offset` and `retreat` center the rays on the shifted metric.
   `Fine` bounds all fixed spatial derivatives with powers of
   \(y^{1/32}\) up to constant rescaling. Smooth interpolation gives
   order 31 for the free fields, 30 for the actual complementary momentum
   and 29 for the lapse correction and shift. The complementary momentum
   can have a linear term here.
2. At half the displacement, test the constraints with half the computed
   momentum. `trial_scalar` and `trial_vector` control the residual.
   The actual complementary equation and interpolation yield
   `offset_P_half`, with second-difference order \(13/8\). The analogous
   calculation for the lapse and shift gives `gauge_half` of order \(12/8\).
3. `offset_speed` and `offset_force` apply these bounds to the actual ADM
   derivatives. The dyadic argument from the central proof recovers their
   linear Taylor term and the uniform remainder, retaining decay through
   repeated spatial integration by parts.
4. The leading gradient of E and the linearized clock gradient are
   proportional. Their skew bracket cancels exactly at each site even
   after separate position and momentum clipping. `static_split` leaves
   only the penalty and the true nonlinear error. By `penalty_mag` the
   first gradient costs \(C\sqrt E/k_j^8\). By `jet_mag` the full energy
   gradient costs \(Ck_j^2\sqrt E\). Boundedness of y and `static_size`
   imply a nonlinear error bounded by \(C\sqrt E\,\ell/k_j^6\).
5. `static_band` now bounds each contribution by \(CE\ell/k_j^4\),
   summable in three dimensions. `static_transport` obtains the full
   classical differential inequality and `static_nine` feeds it into the
   established semiclassical Osgood argument. Neither a smooth minimizing
   translation nor a choice of orbit representative is required.

## Verification

The series includes 41 modules with 213 theorems and 3,304 source lines.
Incremental Lean checks used `--trust=0 -DwarningAsError=true -j2`.
The separate `#print axioms` audit covered all 258 public declarations.
The only dependencies were `propext`, `Classical.choice` and `Quot.sound`.
The existing `TorusOsgoodOverlay` suffices.

## What can tell time on these histories?

The [classical computation](TorusStatic.md) supplies the two geometric
hypotheses above. Import `TorusStaticSilence` for the combined results in
`ADM.Quantum.Osgood.Static`. For **every** atlas, `family` gives \(a,\delta>0\)
and a single continuation for the whole family \(\|e\|\le\delta\).
The exact Einstein histories have constant shape and varying scale.
Neutral packets centered at any of these shapes track them on \(|t|\le a/2\).
`tracking` gives the uniform limit for any localized initial family and any
bounded continuous function of the scaled labels.

`no_contrast` tests the operational consequence. Take any fixed finite ordered
list of bounded continuous invariant tests of the scaled variables. Assign
arbitrary observation times in that interval to the list, then change every
time. The difference between the two resulting Heisenberg products applied
to the packet goes to zero in norm, uniformly over both assignments.
This rules out a nonvanishing contrast from these tests in the limit.
The statement allows fixed all-mode tests. It leaves open tests of
fluctuations on the \(\sqrt{\hbar}\) scale, instruments with external
time dependence and lists whose length grows as \(\hbar\) decreases.
