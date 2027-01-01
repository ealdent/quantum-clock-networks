# Spatial symmetry selects the possible normal transitions

Let \(J\) be a complex linear map from the wave space into an inner
product space. Positivity enters through the target norm. The source
may carry null vectors, and the target need not be complete. Write
\(T(f)=JH_F(f)p\) for the transition from the initial wave \(p\), with
the coefficient \(F\) of density weight \(-w\) and external lapse of
weight \(w\). All averages below use the normalized torus measure.

## The hypothesis that does the work

In DensityCovADMBase, System takes any complex vector space with a
real-linear family of normal operators and axis shifts obeying

\[
 [D_i(h),H_F(f)]=iH_F(\rho_w(i,h)f),\qquad
 \rho_w(i,h)f=h\,\partial_i f+w(\partial_i h)f .
\]

The weighted construction in DensityCovADM specializes this to the actual ADM wave
operators using Half.weighted_DH and the divergence of a single-axis
shift. No relation between two normal operators enters.

Suppose \(JH_F(f)D_i(h)p=0\) for all \(i,h,f\). Exact spatial invariance
of \(p\) suffices. If only \(JD_i(h)p=0\), preservation of the null
space by \(H_F(f)\) on an invariant domain suffices. This follows from
normal symmetry on that domain but can also hold independently.
System.covariant needs spatial symmetry only between the vectors
\(H_F(f)p,H_F(g)p\). Substituting the commutator in that symmetry
equation and conjugating the first factor gives

\[
 \langle T(\rho_w(i,h)f),T(g)\rangle+
 \langle T(f),T(\rho_w(i,h)g)\rangle=0 .
\]

The stronger domain formulation is System.Core.quotient, with
weighted_core and weighted_quotient as its ADM interfaces. For an
exactly invariant \(p\), weighted_covariant only needs \(H_F(f)p\in W\)
and symmetry of \(D\) on \(W\). Neither \(p\in W\) nor invariance of
\(W\) is necessary for that one-step statement.

## Consequences

Let \(c=\|T(1)\|^2\). The previous complex Ward classification fixes
both parts of the matrix element, without continuity of \(T\).

* For \(w\notin\{1/2,1\}\), weighted_null forces \(T=0\). In particular
  ordinary_null applies to the prescribed ADM lapse \(F=1,w=0\).
* For \(w=1\), whole_mean gives \(T(f)=\mathrm{avg}(f)T(1)\).
  The kernel is \(c\,\mathrm{avg}(f)\mathrm{avg}(g)\).
* For \(w=1/2\), half_covariance gives
  \(c\,\mathrm{avg}(fg)\). A surviving map is injective on real
  smearings. By half_orthogonal its entire image is orthogonal to
  every \(Jq\) with \(q\in W\) and \(JD(X)q=0\) for all shifts.
* At every weight, unit_detects shows that \(T(1)=0\) kills all of
  \(T\). These are necessary conditions. They do not construct a
  nonzero realization of either exceptional branch.

## Which words survive

In DensityCovADMWords, assume a common invariant core, initial
invariance modulo \(J\), spatial symmetry and normal descent.
System.Core.word_null kills every nonempty normal word at
nonexceptional weights. For \(w=1\), System.Core.word_invariant and
System.Core.word_mean prove

\[
 JH_F(f_1)\cdots H_F(f_n)p
   =\left(\prod_{a=1}^n\mathrm{avg}(f_a)\right)JH_F(1)^np .
\]

Each intermediate word remains spatially invariant modulo \(J\)
for all axis shifts. This uses the vanishing torus mean of
\(\rho_1(i,h)f=\partial_i(hf)\).

## A test of the dust representation

For the ordinary lapse, \(H(1)\) preserves the exact spatial kernel.
Consequently ordinary_tower in DensityCovADMOrdinary proves

\[
 JH(f)H(1)^np=0\qquad(n\ge0)
\]

on a domain containing the invariant wave and stable under all the
ordinary normals, **without normal symmetry or descent**. These are
nonzero polynomial waves if \(p\ne0\) and \(f\ne0\), by H_injective.

In fact the one-step result alone excludes a norm-preserving extension
of any dust-band encoding. If the domain contains \(H(f)\) applied to
the constant seed for every smooth lapse and \(D\) is symmetric there,
no_dust_extension exhibits a disagreement on the spatial part of the
domain. The first unit-lapse excitation has zero norm under \(J\) and
positive norm under every band encoding. The reduced dust construction
uses the spatial sector and the unit lapse. Its own hypotheses do not
impose this larger domain.

## Full momentum lattice in the half-weight branch

DensityCovADMMomentum and DensityCovADMHalf construct, for each
\(k\in\mathbb Z^3\),

\[
 v_k=H_F(\cos(k\cdot x))p-iH_F(\sin(k\cdot x))p .
\]

For the actual half-weight ADM generators and an exactly invariant
wave, halfMode_eigen proves \(D_i(1)v_k=k_i v_k\) already in the
polynomial wave space. Under the same spatial symmetry hypothesis
as half_covariance, halfMode_norm and halfMode_orthogonal give
\(\langle Jv_k,Jv_l\rangle=c\,\delta_{kl}\). For \(c>0\) these are
complex-linearly independent. Hence half_finite kills the whole
transition in finite-dimensional targets. In any surviving realization,
half_unbounded proves that for each axis and each finite \(C\) some
\(v\in W\) satisfies \(\|JD_i(1)v\|>C\|Jv\|\). This is an assertion
about infinitesimal generators. It assumes no exponentiation, essential
self-adjointness or completeness of the momentum family.

## Modules

The common namespace is ADM.Quantum.DensityCov. Import DensityCovADM
for the mixed bracket, word identities and the three cases.
DensityCovADMOrdinary adds the comparison with the band encodings.
DensityCovADMHalf adds the lattice and unboundedness results.
