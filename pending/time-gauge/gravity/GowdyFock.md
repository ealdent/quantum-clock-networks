# Which evolution can one physical representation support?

The [classical calculation](GowdyUV.md) finds a summable antilinear
part for the scaled variables. The following construction turns that
test into an equivalence for an **actual unitary** in the specified
quantum sector. This is a direct proof for independent canonical planes.
The physics of scaling and unitary dynamics is discussed in
[Corichi, Cortez and Mena Marugán, sections III–IV](https://arxiv.org/pdf/gr-qc/0603006#page=7).
The obstruction for the original variables also appears in
[Torre](https://arxiv.org/abs/gr-qc/0206083).

For one real harmonic per positive integer take \(H=L^2(\mathbb R)\),
with the unit oscillator ground state as reference at each site.
[The local construction](GowdyWeyl.md) gives the Weyl conjugations for
any real determinant-one matrix. [The infinite product](GowdyProduct-notes.md)
is the Hilbert completion of finite changes of this reference, with
null vectors identified. No square-integrable infinite product of
Lebesgue measures is presumed. [The measurement construction](GowdyMeasure-notes.md)
realizes the completion as an ordinary \(L^2\) space over a probability law.

## A necessary and sufficient condition

[GowdyFockCriterion](GowdyFockCriterion.lean) proves that **some**
unitary conjugates all single-site Weyl operators by the prescribed
matrices \(M_k\) iff \(\sum_k|\beta(M_k)|^2<\infty\).
The necessity direction includes unitaries with no prescribed
factorization. This gives strongly continuous scaled dynamics and rules
out any such unitary for the unscaled evolution between distinct areas,
for every fixed \(\rho>0\) in the complex structure \(q+ip/(\rho k)\).

[GowdyFockSchur](GowdyFockSchur.lean) proves that a bounded map commuting
with all local Weyl operators is scalar. Each one-site matrix block is
scalar, so successive sites reduce every finite word coefficient to a
vacuum coefficient times a Gram entry. Density gives the claim.
Two implementers therefore differ only by a phase.

Let \(B_t\) implement the transfer from area one to \(t\), with positive
vacuum overlap on each site. [GowdyFock](GowdyFock.lean) uses
\(U(t,s)=B_t B_s^{-1}\). It implements the exact classical transfer
and obeys \(U(u,t)U(t,s)=U(u,s)\) in any time order. The evaluation
\((s,t,\psi)\mapsto U(t,s)\psi\) is jointly continuous. This does not
require the positive-overlap implementers themselves to compose exactly.

## Limit on any fixed measurement

Compare the histories prepared at \(s\) in the reference vacuum and
observed at \(t\) or \(u\). Write \(M_t=M(s,t)\) at each frequency.
The matrix in the overlap is **\(D=M_t^{-1}M_u\)**, with this
multiplication order. [Relative](GowdyRelative.lean) uses Weyl
covariance of the composite unitary to prove square summability for
this sequence. [Fidelity](GowdyFidelity.lean) and
[Overlap](GowdyFockOverlap.lean) give
\[
 L(s;t,u)=\frac14\sum_{k\ge1}\log(1+|\beta(D_k)|^2),\qquad
 |\langle\psi_t,\psi_u\rangle|=e^{-L(s;t,u)}>0.
\]

For equal prior probabilities and normalized vectors \(x,y\), the exact
minimum binary error is
\[
 \tfrac12\left(1-\sqrt{1-|\langle x,y\rangle|^2}\right).
\]
[QuantumBias](QuantumBias.lean) proves the bound directly from the two
quadratic inequalities for an effect. [QuantumOptimal](QuantumOptimal.lean)
constructs an attaining projector onto a line in the span, or the zero
projector for the same ray. It commutes with every unitary fixing both
states. This is the pure-state Helstrom bound. It applies even when all
modes in the sector are available at once.

These formulas use one real tower. The spatial translation rule requires
[the sine and cosine pair](GowdyPair.md) and the joint constraint. The
zero mode and the global variables do not enter this calculation.
