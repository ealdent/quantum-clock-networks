# Positive metrics on the cyclic half-density domain

Fix any allowed scalar interaction \(u\) and cosmological constant \(\Lambda\).
Write \(W\) for the space generated from the constant wave \(1\) by finite words
in \(H_f\), with arbitrary smooth real smearings and lapse \(f/\sqrt v\), where
\(v=\sqrt{\det q}\). It is also stable under \(D_X\) and the structure shifts
by [JetWardCyclic.lean](JetWardCyclic.lean). All results below include
\(u+2\Lambda\equiv0\).

## Classification

A complex sesquilinear form \(G\) on \(W\), conjugate-linear in its first
entry, is nonnegative on the diagonal, normalized at \(1\), and makes every
\(H_f,D_X\) symmetric if and only if
\[
 G(p,q)=\int_{[0,\infty)}
 \left\langle \iota\big[(\sigma p)(\sqrt t\,\cdot)\big],
               \iota\big[(\sigma q)(\sqrt t\,\cdot)\big]\right\rangle
 \,d\mu(t)
\]
for a probability law \(\mu\) with all moments finite. Here \(\iota\) is
the standard Gaussian polynomial embedding from [HalfFock.lean](HalfFock.lean).
The map \(\sigma:W\to P\) is onto the cylinder polynomials on smooth profiles
and satisfies
\[
 \sigma 1=1,\quad \sigma(H_f p)=B_f\,\sigma p,\quad
 B_f(h)=\operatorname{avg}(fh),\quad
 \sigma(D_Xp)=D_X^{\rm Fock}\sigma p,\quad \sigma(S_{f,g}p)=0 .
\]
The average uses normalized torus volume. The parameter \(t\) is variance,
not an evolution coordinate. Its moments are unique even if the law is not.

* [JetStatesForms.lean](JetStatesForms.lean), `gram_classification`, starts
  from the form itself and derives Hermiticity from diagonal nonnegativity.
* [JetStatesClassification.lean](JetStatesClassification.lean), `classification`,
  gives the equivalent statement for \(G(p,q)=\langle Jp,Jq\rangle\).
  `realize_dense`, `realize_kinematic` and `realize_represents` construct
  the cyclic Hilbert realization for every law. The Hilbert space is the
  closed span of the realized polynomials in the space of square-integrable
  vector fields. No density in the ambient direct integral is presumed.
  `Represents.same_moments` is the exact equivalence criterion for two laws.
* In [JetStatesRadical.lean](JetStatesRadical.lean), `defects_eq` and `minimal`
  identify \(\ker\sigma\) both as the span of normal-word permutation
  differences and as the smallest \(H\)-stable subspace containing all
  structure-shift images. The quotient is linearly equivalent to \(P\).
* In [JetStatesKernels.lean](JetStatesKernels.lean), `Kinematic.dichotomy`
  gives the only possible kernels. If \(\|JH_1 1\|^2=\int t\,d\mu>0\),
  the kernel is exactly \(\ker\sigma\). Otherwise \(J\) has rank one with
  \(Jp=\epsilon(p)J1\) for the physical amplitude \(\epsilon(p)=(\sigma p)(0)\).

## Why the commuting polynomial model is exact

There are two independent steps.

1. **Descent to a commuting model.** The symmetry assumptions imply
   [the cyclic commutation theorem](JetWardRestricted.lean). The induced
   normal action is well defined on the range of \(J\).
   [JetStatesTaylor.lean](JetStatesTaylor.lean) and
   [JetStatesSubstitute.lean](JetStatesSubstitute.lean) make substitution
   of commuting operators \(A_f\) into actual polynomial functions well defined.
   A finite frame reproduces each profile occurring in the polynomial
   via \(f=\sum_e\operatorname{avg}(fe)e\). Starting with
   \(T_0(p)=p(0)J1\), set \(T_{n+1}(p)=\sum_e A_e T_n(d_e p)/(n+1)\).
   The Taylor sums stabilize once the frame and degree suffice. This uses
   no topology on the operators. The vacuum functional is positive and
   spatially invariant by [JetStatesMoments.lean](JetStatesMoments.lean).
   The variance representation then follows from
   [HalfMomentsRepresentation.lean](HalfMomentsRepresentation.lean).
2. **Existence on the actual ADM waves.** Word permutations alone do not
   rule out extra relations. [JetStatesCount.lean](JetStatesCount.lean)
   and [JetStatesKeep.lean](JetStatesKeep.lean) prove that setting every
   integrated label outside a specified dilation weight to zero preserves
   all polynomial relations among active labels. The proof counts the
   discarded factors separately using finite interpolation and the local
   Euler identities. It would be insufficient to project the total weight
   of each monomial. We keep weight \(-1/4\). The potential of weight
   \(3/4\) drops out. A kinetic contraction between allowed weights \(c,d\)
   has weight \(c+d-9/4\le-3/4\), so it drops out as well. Only curvature
   and the scalar gradient survive in the action of a normal generator.
   See [JetStatesProject.lean](JetStatesProject.lean).

On flat metrics the remaining label is
\(\operatorname{avg}(f|\nabla\phi|^2/2)\).
[JetStatesWeak.lean](JetStatesWeak.lean) proves by integration by parts that
for \(\phi_k=2h\sin(kx_0)/k\),
\[
 \operatorname{avg}(f|\nabla\phi_k|^2/2)\longrightarrow
 \operatorname{avg}(fh^2)
\]
for every fixed smooth \(f,h\). These weak tests suffice for any fixed
polynomial. Smooth positive functions have smooth square roots, and
polynomial interpolation extends equality from positive profiles to every
profile. [JetStatesSeparate.lean](JetStatesSeparate.lean) proves separation,
and [JetStatesSymbol.lean](JetStatesSymbol.lean) constructs the actual
quotient map \(\sigma\). Flat configurations are witnesses to separation.
The ADM test space still contains arbitrary metrics and scalar fields.

## The Hilbert-space physical state

The algebraic amplitude \(\epsilon\) is fixed independently of \(\mu\)
by [JetWardPhysical.lean](JetWardPhysical.lean). In a complete realization
with dense range, a nonzero vector \(w\) satisfying
\(\langle w,JH_f p\rangle=0\) for every \(f,p\) exists exactly when
**some** representing variance law has positive mass at zero. Every such
vector also satisfies the weak spatial and structure-shift equations.
The solution space is at most one dimensional.

Let \(v_0\) be the orthogonal projection of \(J1\) onto the weak solutions
and \(r_*=\|v_0\|^2\). Then
\[
 r_*=\max_{\nu\,\mathrm{representing}\ G}\nu(\{0\})
    =\max\{r:\ r|\epsilon(p)|^2\le \|Jp\|^2\text{ for all }p\}.
\]
In particular a positive \(r_*\) gives the continuous amplitude
\(\epsilon(p)=\langle v_0,Jp\rangle/r_*\). Mere inclusion of algebraic
kernels does not suffice for continuity.

* [JetStatesAtom.lean](JetStatesAtom.lean), `Kinematic.dominates_iff`,
  subtracts \(r\) times evaluation at zero from the invariant vacuum
  functional. Domination makes the remainder positive. Represent it and
  add back \(r\delta_0\). This explains the existential quantifier over laws.
* [JetStatesProjection.lean](JetStatesProjection.lean), `maximal_atom`, `solutions_eq`,
  proves attainment by orthogonal projection. The projection of each
  \(Jp\) is \(\epsilon(p)v_0\).
  [JetStatesCriterion.lean](JetStatesCriterion.lean) gives
  `solution_iff_atomic`, `extension_iff` and `realize_solution_iff`.
  Density is necessary to exclude extraneous vectors orthogonal to all
  tests when discussing the dimension of the solution space.
* [JetStatesMomentBound.lean](JetStatesMomentBound.lean),
  `Represents.moment_test`, eliminates the search over laws. For any one
  representing law and every real \(r\),
  \[
   r\le r_* \quad\Longleftrightarrow\quad
   r|q(0)|^2\le\int |q(t)|^2\,d\mu(t)
   \quad\text{for every }q\in\mathbb C[X].
  \]
  Subtracting an atom at zero affects only the ordinary square tests in
  the Stieltjes criterion. The tests multiplied by \(X\) stay unchanged.

## What finite data can decide

[JetStatesExamples.lean](JetStatesExamples.lean), `fixed_response`, realizes
every \(0\le r<1\) by the law
\(r\delta_0+(1-r)\delta_{1/(1-r)}\). The physical weight is exactly \(r\).
Every example has identical one-normal covariance
\(\langle JH_f1,JH_g1\rangle=\operatorname{avg}(fg)\) and the same
minimal kernel.

[JetStatesBlind.lean](JetStatesBlind.lean), `Cloud.indistinguishable`,
strengthens this. Specify any finite list of pairs of cyclic vectors and
any \(n\). Two normalized, positive, densely cyclic realizations agree
exactly on those Gram entries and on **all** normal-word pairs of combined
length at most \(2n\), with arbitrary smooth smearings. They have the same
positive response and minimal kernel. Only one has a nonzero weak Hilbert
solution.

The witnesses use finite lists of variances. Starting from \([0]\) and
\([1]\), append to each list a copy of the other shifted up by one.
Each step gains one matched degree because \(q(X)-q(X+1)\) drops a degree.
A common extra atom at one ensures positive response. On the side without
zero, a polynomial vanishing at every variance node and nonzero at zero
forces \(r_*=0\). See [JetStatesCloud.lean](JetStatesCloud.lean),
[JetStatesFinite.lean](JetStatesFinite.lean) and
[JetStatesDegree.lean](JetStatesDegree.lean).

This is a worst-case obstruction for prescribed Gram data and finite word
order. It does not address all possible measurements or assert that each
individual law is indistinguishable from one with a different answer.
The classification concerns this cyclic half-density domain and its weak
constraint equations. It supplies no self-adjoint extensions of the ADM
generators, gauge-invariant geometry, or dynamics of an emergent clock.
