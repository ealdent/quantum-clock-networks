# A positive Hilbert completion for the unit-lapse cyclic sector

Work on the torus in the scalar-coupled ADM model. Use the unit-lapse
normal \(H=H(u,\Lambda,1)\) as the reduced Hamiltonian, with the
spatial constraints imposed. The initial vector \(1\) denotes the
constant wave. For every admitted interaction \(u\) and every real
\(\Lambda\), the cyclic sector is

\[
  \mathcal D=\operatorname{span}_{\mathbb C}\{\psi_n=H^n1 : n\ge 0\}.
\]

The earlier `dustPower_free` theorem from `ADMDustWitness` in namespace
`ADM.Quantum` gives linear independence. Each spatial constraint
annihilates every vector of this sector. The identity
\(H\psi_n=\psi_{n+1}\) makes the sector invariant under the reduced
Hamiltonian. The proof does not impose the normal constraint on
these states.

## What is chosen

Choose \(a<b<0\) and a finite, nonzero, atomless Borel measure \(\mu\)
on \([a,b]\). The measure is new input. Ordinary Lebesgue measure is
available on every such band. The map and positive form are

\[
  J\left(\sum_n c_n\psi_n\right)(E)=\sum_n c_n E^n,\qquad
  (x,y)_\mu=\int_{[a,b]}\overline{Jx(E)}\,Jy(E)\,d\mu(E).
\]

The expansion is unique. A nonzero polynomial has only finitely many
roots, so its squared norm is positive. Complex polynomials in the
real coordinate separate points and are closed under conjugation.
Stone–Weierstrass and finite-measure approximation give density in
\(L^2([a,b],\mu;\mathbb C)\). Thus this is the full Hilbert completion
of the cyclic sector for the displayed form. The proofs work without
assuming the measure has full support.

## What follows

The unique bounded extension intertwining the original action on the
dense sector is \(M_E f(E)=E f(E)\). It is self-adjoint, has norm at
most \(-a\), and satisfies

\[
  a\lVert f\rVert^2\le
  \operatorname{Re}\langle f,M_E f\rangle\le b\lVert f\rVert^2.
\]

It has no nonzero normalizable eigenvectors. The exponential series
converges in operator norm and gives the unitary group
\(U(t)f(E)=e^{-itE}f(E)\) almost everywhere. For any initial datum
in the completion this is the unique strong solution of
\(i\partial_t f=M_E f\). For data in the original sector the
convergent series consists of the represented original powers,
\(\sum_{n\ge0}(-it)^n JH^nx/n!\).

At different times no nonzero wave returns to the same ray. At a
nonzero time every fixed phase level is countable, hence null.
Projection onto the state prepared at one time has probability one
then and strictly less than one at every different time.

## Stronger claims for Lebesgue measure

Write \(v=J1\). The closed linear span of \(U(t)v\) is the entire
Hilbert space. This follows by differentiating in closed invariant
subspaces and recovering all powers of the coordinate. For Lebesgue
measure the seed matrix element has magnitude bounded by
\(2/|t|\) for \(t\ne 0\), by the endpoint formula for the integral
of \(e^{-itE}\). Cyclicity then gives

\[
  \lim_{|t|\to\infty}\langle g,U(t)f\rangle=0
\]

for all pairs of waves. Consequently every fixed rank-one test has
probability tending to zero, excluding even approximate projective
returns at unbounded times. This stronger conclusion was proved for
Lebesgue bands. Atomlessness alone was used for exact separation.

For any nonzero wave, take the full orbit with a bijective labeling
by the real group parameter. Form the distance
\(\sqrt{1-P(s,t)}\) from the binary transition probability between
the two preparations. It equals the operator norm distance between
their rank-one projections. The project's `Pace.Fits` conditions
hold for the given parameter. Every assignment satisfying the same
conditions differs by an affine transformation with nonzero slope.
`DustClock` invokes `Untold` for this geometric step with its auxiliary
invariant functional set to zero. The actual nonzero quantum histories
are supplied separately by the strong solution theorem.

## An observable limitation

The seed return probability at \(t=0\) is one. For \(t\ne 0\),
put \(w=b-a\). Then

\[
  P_v(t)=\frac{|e^{-itw}-1|^2}{(tw)^2}.
\]

It vanishes precisely when \(tw\) is an integer multiple of
\(2\pi\), and depends only on the dimensionless product \(tw\).
In particular the unit-width bands \([-4,-3]\) and \([-2,-1]\)
have normalized seeds and give identical seed transition data for
every pair of times. No linear isometry between them intertwines
their absolute Hamiltonians, by the bounds on the first moment.
This is consistent with an additive energy shift producing a global
phase. The calibration result leaves the energy origin and time unit
undetermined.

The construction addresses the reduced unit-lapse cyclic sector.
It gives no physical selection rule for the spectral measure, no
pointwise positivity theorem for a dust density, no representation
of all local operators in the completion, and no derivation of the
dust gauge or the unrestricted quantum gravity constraints.

## Lean entry points

* `DustBand`, `DustDense` and `DustCyclic` give the dense injection,
  positive form, approximating sequences and uniqueness of the bounded
  extension. `DustMultiply` and `DustBounds` give its operator properties.
* `DustEvolution` and `DustDynamics` prove the group, convergence and
  strong initial-value results. `DustReadings` gives exact separation.
* `DustCyclicity`, `DustOrbit`, `DustInterval` and `DustFading` prove
  the dense orbit span, endpoint bound and large-time limits.
  `DustClock` gives affine calibration.
* `DustChoice` and `DustResponse` give the inequivalence and explicit
  seed probabilities. The combined counterexample is
  `DustEnergy.Band.same_data_different_energy`.
* `ADMDustEnergy` specializes the construction to the actual ADM
  sequence. Main theorems in `ADM.Quantum` include `dust_spatial`,
  `dust_encoding`, `dust_intertwines`, `dust_extension`, `dust_series`,
  `dust_history` and `dust_time`.

Each module was checked incrementally in Lean 4.24.0 with
`--trust=0 -DwarningAsError=true`. The 16 modules have 97 axiom reports,
all using only the standard Lean axioms. The local Mathlib cache lacked
`Mathlib.MeasureTheory.Function.ContinuousMapDense`, so the unchanged
source from the pinned Mathlib checkout was compiled in an isolated
scratch overlay. The proof imports the ordinary Mathlib module by name.
No custom Mathlib source is needed.
