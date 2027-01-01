# Initial states in the exact translation-neutral Hilbert space

Import `TorusPacket`. The namespace is `ADM.Quantum.AntiWick.Infinite.Packet`.
The main chart result is `Chart.einstein`. It constructs one normalized family
of physical preparations, proves convergence to the uniform translation orbit,
and controls its initial energy measurements over the full scale window.

## Which classical data qualify

Let \(\alpha\) assign a complex amplitude to every shear mode and both circular
signs of every polarized site. A site \(i\) has forward wavevector \(k_i\).
The three hypotheses in `Balanced` are

\[
  \sum_i k_{ij}\bigl(|\alpha_{i,+}|^2-|\alpha_{i,-}|^2\bigr)=0,
  \qquad j=0,1,2.
\]

The sum is `HasSum` over sites. The two signs at each site are paired first.
Separate summability of the unsigned charges is unnecessary. The five
homogeneous shears have zero character.

On the existing chart use `Chart.canonical b ρ x p`. This is
`Clip.encode (Chart.unitFrame b) ρ x p`, equivalently `b.unit • Clip.encode b ρ x p`.
The unit-one decoder returns exactly `slots x` and `slots p`.
Writing \(X,P\) for the true Fourier coefficients after the chart envelope,
the squared-modulus difference at each site is

\[
 |\alpha_{i,+}|^2-|\alpha_{i,-}|^2
  =-\bigl(X_{i0}P_{i1}-X_{i1}P_{i0}\bigr).
\]

The sign comes from the two circular choices in `Clip.encode`. The positive
widths cancel site by site. `Chart.sum` therefore gives the negative of
`u.charge d j`. By `Chart.balanced_iff`, on `TorusAtlas.Ball s u.t d`
balance is equivalent to `LatticeExact.Vacuum c (u.z d) (u.W d)`. This uses
the existing infinite-dimensional chart solution of the other equations.
It says nothing about arbitrary data outside that chart.

## What the state family measures

Take `ψ := launch α hb` for `hb : Balanced α`. For **every** real \(h>0\),
`ψ h` is a unit vector in `↥neutral`, the full charge-zero subspace of the
occupation Hilbert space. The tests and cutoffs may be chosen after the family.

* `launch_localized hb` is the common interface. For every neighborhood \(U\)
  of \(\alpha\) in the product topology, the expectations of **all** invariant
  measurable effects in \([0,1]\) vanishing when \(\sqrt h\,y\in U\) tend
  uniformly to zero. Here \(y\) is the raw dimensionless coherent label.
* `Localized.limit` gives
  \(\|(A_h(f)-f(\alpha))\psi_h\|\to0\) for a bounded measurable real symbol
  \(f\) invariant under the three translations and continuous at \(\alpha\).
  Here \(A_h(f)\) is the physical anti-Wick operator of \(f(\sqrt h\,y)\).
  `Localized.varying` also allows bounded invariant families with a common
  local limit. The norm concerns the action on this state.
* `Localized.orbit_limit` gives, for every bounded continuous real \(f\)
  without an invariance requirement,

\[
  \int f(\sqrt h\,y)|(\mathrm{analyze}\,\psi_h)(y)|^2\,d\mathrm{law}(y)
  \longrightarrow
  \frac{1}{(2\pi)^3}\int_{[0,2\pi]^3} f(R_\theta\alpha)\,d^3\theta .
\]

Here `law` is the unrestricted product Gaussian, and `orbit` is the threefold
normalized circle integral, using the true characters. The proof derives
invariance of the Husimi law from the neutral occupation expansion and
rotation invariance of the product measure. Averaging any bounded continuous
test gives an invariant one with exactly the same expectation, at every \(h\).
This automatically handles nontrivial stabilizers. Individual non-invariant
coordinates need not concentrate at their values at a chosen origin.

## Exact preparation when the center is square summable

`Fixed.planck_iff` shows the usual normalized full coherent coefficients at
\(\alpha/\sqrt h\) exist precisely for `SquareSummable α`. Necessity already
follows from the one-particle coefficients relative to the nonzero vacuum
coefficient. Sufficiency uses Hilbert-norm convergence of coherent vectors
over complete finite sections. `Fixed.vector_coeff` identifies every
coefficient. `Fixed.marginal_diagonal` identifies the finite Gaussian laws.

In this case `launch_fixed` uses the orthogonal projection of that original
coherent vector, normalized in the full Hilbert space. For the squared norm
\(p_h\) before normalization, `Fixed.success_pos` and `Fixed.subexponential` prove

\[
       0<p_h\le1,\qquad h\log p_h\longrightarrow0
       \quad(h\downarrow0).
\]

The lower bound uses the following construction.

1. Write \(t_i=|\alpha_i|^2\) over all modes. `Balanced.dominated` gives a
   finitely supported, exactly neutral rational intensity \(v\) with
   \(0\le v_i\le t_i\) and \(\sum(t_i-v_i)<\eta\) for any \(\eta>0\).
   First shrink by a factor just below one, then round down on complete
   sections. Correct the defect by a rational linear right inverse on the
   span of the active characters. The lifts of the three coordinate vectors
   have fixed finite support. On active correction slots the initial shrink
   leaves strict slack. The correction tends to zero, taking sections large
   and then grids fine. Empty modes stay empty.
2. Write \(v_i=\mu_i/q\), where the occupation \(\mu\) has zero total
   character. The single occupation \(\lfloor1/(qh)\rfloor\mu\) is neutral.
   An elementary factorial estimate bounds its probability at the rational
   center from below by \(h^D/C\), with \(D\) the finite mode count.
3. Compare that same coefficient at the original center. All unnormalized
   monomials are at least as large in modulus. The squared exponential
   normalization costs only \(\exp[-\sum(t_i-v_i)/h]\). Thus
   \(p_h\ge C^{-1}h^D e^{-\eta/h}\) for small \(h\), with \(C,D\) allowed to
   depend on \(\eta\). The rational center is used only to bound a coefficient.
4. A miss of a fixed finite-coordinate neighborhood has unprojected
   probability at most \(2^d e^{-\delta^2/(2h)}\) for a suitable cylinder
   radius \(\delta>0\) and dimension \(d\). Positivity and invariance permit
   division by \(p_h\) after projection. `Fixed.event_rate` gives a bound
   \(e^{-b/h}\) for all invariant miss effects for each fixed neighborhood,
   with some \(b>0\) and all sufficiently small \(h\).

No finite unpaired first or second charge moment enters. The estimate does
not establish a sharp polynomial asymptotic for \(p_h\).

## Arbitrary widths and non-square-summable centers

`Balanced.family` works for every balanced label. It approximates by
finite-support centers with rational intensities. Rounding is corrected by
adding occupation of the needed sign on three unit-axis sites. The added
intensity vanishes because the paired drift tends to zero. The phases on
previously active slots are preserved. `Balanced.tiles` and `full_limit`
give exhausting sections with zero-extended centers converging coordinatewise.

Each center produces a normalized projected state with the other modes in
vacuum. A diagonal choice of section works for all sufficiently small real
\(h>0\), with control of both the projection probability and all invariant
events missing that section's shrinking cylinder. Thus the conclusion holds
for one family without a uniform cutoff-dependent rate. When \(\alpha\)
is outside \(\ell^2\), `launch_finite` uses this construction. There is no
literal infinite coherent ket at that center in the chosen representation.

## Scope of the Hamiltonian statement

`Chart.quantumFrame b hh` retains all widths and sets the frame unit to
\(\sqrt h\), so its Planck parameter is \(h\). For a window of radius \(a\),
the conditions \(\|x\|,\|p\|\le a/4\) ensure clipping is the identity at the
classical point. `Chart.uniform` proves

\[
   \sup_{|r-s|\le a}
   \|(\mathrm{Clip.energy}_{h}(r)-u.H(r,x,p))\psi_h\|\to0 .
\]

`Chart.uniform_cutoffs` proves the same initial measurement statement for
`Clip.finite` jointly as \(h\downarrow0\) and the mode cutoff grows to all
sites. Neither limit needs to be taken first. The theorem compares the
Hamiltonians at the same prepared data \((x,p)\) across trial scales. It
does not propagate the state or assert a semiclassical trajectory. It gives
no uniformity over a varying family of widths or over the entire Hilbert
unit sphere.

## Verification

The root imports 26 support modules with prefix `TorusPacket`. All 27
modules were checked incrementally using Lean 4.24.0 with
`-j2 --trust=0 -DwarningAsError=true`. The 73 printed axiom lists contain
only `propext`, `Classical.choice` and `Quot.sound`. See the time-gauge verifier for the project dependency order.
