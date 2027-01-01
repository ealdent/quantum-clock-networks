# A self-adjoint metric change and a clock from its joint spectrum

[GowdySpectrum.lean](GowdySpectrum.lean) collects the main results in
`ADM.Gowdy.Operator.Spectrum`. They use the operator and inner product
of [GowdyOperator.lean](GowdyOperator.lean). The open self-adjointness
question in [GowdyOperator.md](GowdyOperator.md) has a positive answer
for the **accumulated** observable on this space.

* `geometric_observable` proves self-adjointness of the original closure,
  exhibits a complete physical eigenbasis, gives the full operator
  domain and identifies the spectrum. The resolvent is compact for
  distinct area endpoints.
* `geometric_clock` proves that two distinct positive area endpoints
  can be inferred from joint spectral edges of this operator and known
  spatial rotations. Each estimate uses finitely many such edges.
  Both the preparation area and a common additive calibration may be
  unknown. Errors in the five measured sequences may tend to zero at
  any rate.
* `Charges.commutes` and `Charges.attained` show that the required
  rotations define compatible quantum events and that every requested
  edge is attained in a physical unit vector.

This is an inverse spectral result in the nonzero-mode sector of
polarized vacuum Gowdy on the three-torus. It assumes the reduced
canonical theory, the areal variable and the quantization in the
previous construction. It requires access to joint spectral edges for
a growing family of harmonics. Neither state preparation nor an
experimental procedure for finding these extrema follows from the
proof. In particular, a single sample of the metric change need not
determine the two areas. The result does not derive time in general
relativity or in unrestricted quantum gravity.

## What the operator measures

Let $s>0$ be the preparation area, $a,t>0$ the ordered endpoints and
$T=2\pi$ the spatial circumference. The Hilbert space is exactly
`Physical.fixed` in the paired tower. Each $k=1,2,\ldots$ has real
cosine and sine quadratures. The independent homogeneous mode is
excluded. The earlier construction fixes $y=\sqrt t\,q$,
$Q=\sqrt{k}\,y(s)$ and $P=y'(s)/\sqrt{k}$ with $[Q,P]=i$.

For a forward interval $a<t$ write
\[
 F_k=\int_a^t F_k(u)\,du =
 \begin{pmatrix}A_k&B_k\\ B_k&C_k\end{pmatrix},\qquad
 c_k=\frac{k(t-a)}2+\frac{1/a-1/t}{16k}.
\]
The integrand is `Renorm.raw k s u`, the exact transfer of the
unscaled physical energy to the initial scaled quadratures. The
operator for one real oscillator is
$A_k Q^2+B_k(QP+PQ)+C_kP^2-c_k$. The prescription subtracts $c_k$
for **each** harmonic and divides the full paired sum by $T$ to give
the spatial mean. Define
\[
 \mu_k=(A_k+C_k)/2,\qquad z_k=(A_k-C_k)/2+iB_k,\qquad
 \nu_k=\sqrt{\mu_k^2-|z_k|^2}=\sqrt{\det F_k}.
\]
The earlier renormalization proof gives $\sum_k|\mu_k-c_k|<\infty$
and $\sum_k|z_k|^2<\infty$. The factor $T^{-1}$ and the finite part
of the subtraction are inherited conventions. All spectral
calculations below retain them.

## Why the original closure is self-adjoint

[The regularizer criterion](GowdySpectrumCriterion.lean) applies to a
densely defined closed symmetric operator $G$. Construct contractions
$B_n\to I$ strongly and bounded $L_n=GB_n$ defined everywhere, with
\[
 |\langle u,L_nv\rangle-\langle L_nu,v\rangle|
 \le C\|u\|\|v\|
\]
uniformly in $n$. For $x\in\operatorname{Dom}G^*$ the estimate bounds
$\|L_nx\|$ by $C\|x\|+\|G^*x\|$. Symmetry gives weak convergence to
$G^*x$ against the original dense domain, and the uniform bound extends
it to all test vectors. The closed linear graph is weakly closed by
separation, so $(x,G^*x)$ belongs to it.

The implementation on the full paired tower starts with the coherent
Gram kernel. Split each coherent label into amplitudes $r$ and
$\sqrt{1-r^2}$, with $r=n/(n+1)$ at the first $n$ sites and $r=0$
elsewhere. Partial inner products with the second copy define bounded
maps by an explicit Gram inequality. Vacuum readout gives $D_n$ and
$B_n=D_n^2$. One- and two-particle readouts give the terms of $L_n$.
The number term involves only the first $n$ sites. The potentially
large factors $(1-r^2)^{-1}$ in pair creation cancel in the skew part,
leaving $2z_k(1+r^2)$, of modulus at most $4|z_k|$. Thus
$C=8(\sum_k|z_k|^2)^{1/2}$ works. The identity $L_n=GB_n$ is proved
on coherent matrix elements and then by closedness on every vector.
See [Pairs](GowdySpectrumPairs.lean), [Regular](GowdySpectrumRegular.lean)
and [Entry](GowdySpectrumEntry.lean).

[SelfAdjoint](GowdySpectrumSelfAdjoint.lean) identifies the entire
physical graph by testing against averaged coherent products. The
adjoint cannot enlarge that graph. This argument actually applies to
every `Prescription` satisfying the two summability hypotheses, with
no uniform sign requirement on the forms. [Core](GowdySpectrumCore.lean)
proves that the closure of `gammaChange` on the original common
`test` domain is exactly `metricMean` and that there is no other
self-adjoint realization agreeing there. Reversing the endpoints
negates the whole graph. For $a=t$ the operator is zero everywhere.

There is also a direct energy-form construction. [Square](GowdySpectrumSquare.lean)
and [Bound](GowdySpectrumBound.lean) complete the square on packets and
their arbitrary finite superpositions. For a forward interval the bound is
\[
 E_0 = \frac{2}{T}\sum_{k\ge1}(\nu_k-c_k).
\]
It is finite, with no claim that this renormalized number is positive.
Completing the original domain in $\langle x,(G+1-E_0)y\rangle$
defines an injective contraction $J$ into the physical space. Its
Friedrichs realization has domain $\operatorname{ran}(JJ^*)$ and is
$(JJ^*)^{-1}-(1-E_0)I$ there. `friedrichs_graph` gives the corresponding
variational identity and `friedrichs_eq` proves agreement with the
original operator.

## Complete spectrum and physical gap

For $a<t$ the instantaneous positive form has determinant $k^2/4$.
The triangle inequality applied to its trace and pair term gives the
integrated estimate
\[
 \nu_k\ \ge\ (t-a)k/2 .
\]
See [Positive](GowdySpectrumPositive.lean). The identity
$\mu_k-\nu_k=|z_k|^2/(\mu_k+\nu_k)$ proves absolute convergence of the
ground shift. A triangular symplectic map with entries
$(r,0,\sigma r,1/r)$, $r^2=C_k/\nu_k$ and $\sigma=-B_k/C_k$ diagonalizes
the integrated oscillator. Its off-diagonal Bogoliubov coefficient
satisfies $2\nu_k|\beta_k|^2=\mu_k-\nu_k$. The product transformation
is therefore implemented on the full Hilbert space and commutes with
every independent site rotation. [Chirp](GowdySpectrumChirp.lean)
and [Canonical](GowdySpectrumCanonical.lean) prove the transformation
on actual Lebesgue $L^2$ representatives and by weak differentiation.
[Diagonal](GowdySpectrumDiagonal.lean) transfers both graph inclusions.

The Hermite ladder is proved total via the coherent expansion. Circular
linear combinations of the two oscillators at each frequency give the
occupation pairs $(n_k,m_k)$. Their rotation phase is
$\exp(i(m_k-n_k)\theta_k)$. The complete physical eigenbasis is indexed
by exactly the finite-support strings satisfying
\[
 \sum_k k(m_k-n_k)=0 .
\]
For these and only these strings the forward spectral readings are
\[
 E_{\mathbf n,\mathbf m} =
 E_0+\frac{2}{T}\sum_k\nu_k(n_k+m_k).
\]
The squeezed ground is simple. A nonempty balanced string has at least
two particles. The first gap is exactly $4\min_k\nu_k/T$, at least
$2(t-a)/T$, attained with one circular quantum of each sign at a
minimizing site. No monotonicity of $\nu_k$ is presumed. Reversal
changes every sign and interchanges the lower and upper edges.
[Rebase](GowdySpectrumRebase.lean) proves that changing $s$ acts by
a determinant-one congruence of the integrated forms, leaving every
reading invariant. The probability distribution of a particular
prepared state can still change.

[Signed](GowdySpectrumSigned.lean) and [Physical](GowdySpectrumPhysical.lean)
cover either orientation. If $b_w$ denotes the complete basis and $E_w$
the signed readings, then
\[
 x\in\operatorname{Dom}G
 \quad\Longleftrightarrow\quad
 \sum_w |E_w\langle b_w,x\rangle|^2<\infty,\qquad
 \langle b_w,Gx\rangle=E_w\langle b_w,x\rangle .
\]
For distinct endpoints a bounded spectral window contains only finitely
many strings. The eigenvalues exhaust the spectrum. `InResolvent G z`
means there exists a bounded everywhere-defined $R$ with
$(x,y)\in\operatorname{graph}G$ iff $R(y-zx)=x$. For $z$ off the
spectrum, retaining the strings with $|E_w|\le |z|+\epsilon^{-1}$
approximates $R$ to operator-norm error at most $\epsilon$. This gives
compactness in Mathlib's `IsCompactOperator` sense.

The orthogonal projections for Borel events are strongly countably
additive. For a unit state $x$ their Born probabilities equal the law
$\sum_w|\langle b_w,x\rangle|^2\delta_{E_w}$. Its second moment is
finite exactly on the operator domain. The mean and centered second
moments equal the operator expressions. `vacuum_statistics` recovers
the previously calculated vacuum mean and variance as integrals
against this probability measure. The previous instantaneous obstruction
on every nonzero coherent test vector still holds.

## How to recover the two endpoints

A pair of known spatial rotations supplies the labels independently of
the squeezed basis. For two distinct frequencies $k,l$ specify angular
charge $+l$ at $k$ and $-k$ at $l$. Other sites are unrestricted apart
from the residual constraint. The selected states are the range of a
single area-independent orthogonal projector. It commutes with every
spectral event of the metric change. A real number belongs to the joint spectrum of that sector exactly
when the simultaneous projection for its singleton event is nonzero. See
[Selector](GowdySpectrumSelector.lean).

For a forward interval the lowest joint reading is
\[
 Y_{kl}=E_0 + \frac{2}{T}(l\nu_k+k\nu_l).
\]
The extremizing state has the prescribed opposite charges and no extra
quanta. For a reversed interval use the highest joint reading, which
changes the sign of this formula for the forward interval. In the
formal definition the boundedness direction of the overall spectrum
chooses the edge. Each requested edge is an outcome of probability one
in some physical unit vector in the selected sector. This existence
claim does not give a protocol for preparing that vector.

For $k=1,2,\dots$ form the signed number
\[
 f_k=\frac{T}{24k}
 \big(-9Y_{k,2k}+2Y_{k,3k}+6Y_{k,4k}
          +3Y_{2k,3k}-2Y_{3k,4k}\big).
\]
The coefficients cancel a common offset. [Five](GowdySpectrumFive.lean)
proves $f_k=\nu_k$ forward, $f_k=-\nu_k$ for the reversed interval
using the forward frequency, and zero for equal endpoints.
[Calibration](GowdySpectrumCalibration.lean) then gives
\[
 f_k=\frac{d}{2}k+\frac{q}{16k}+\rho_k,\qquad
 d=t-a,\quad q=1/a-1/t,\quad \sum_k|\rho_k|<\infty.
\]
A uniform scalar change of renormalization has already canceled from the
spacings. In particular the inverse-area coefficient here follows from
the exact oscillator asymptotics and the proved summability of their
remainder.

Write $S_n=\sum_{k=1}^{n} f_k$, $H_n=\sum_{k=1}^{n}1/k$ and
$D_n(S)=3S_n-3S_{2n}+S_{3n}$. The two estimators are
\[
 d_n=\frac{2f_{n+1}}{n+1},\qquad q_n=16\,\frac{D_n(S)}{D_n(H)} .
\]
The combination $D_n$ cancels both terms in the polynomial $n(n+1)$.
Its harmonic denominator diverges. Therefore $d_n\to d$ and $q_n\to q$.
For $a\ne t$, the two components
\[
 \left(\frac{\sqrt{d_n^2+4d_n/q_n}-d_n}{2},\quad
       \frac{\sqrt{d_n^2+4d_n/q_n}+d_n}{2}\right)
 \longrightarrow (a,t).
\]
This is an asymptotic estimate. Early cutoffs need not give positive
areas, and Lean uses totalized division and real square root. For
nonzero duration the limiting inverse-area term is nonzero and the
radicand tends to $(a+t)^2>0$. At equal endpoints all preparations
give the zero change, so no common positive area can be inferred.

[Noise](GowdySpectrumNoise.lean) and [Recovery](GowdySpectrumRecovery.lean)
allow all five input sequences to have errors tending to a common
unknown constant. After cancellation this leaves $o(1/k)$ on $f_k$,
whose partial sums are $o(H_n)$. The formula still converges.
For $n>0$ it uses only harmonic indices up to $12n$. The theorem bounds the harmonic indices used. It gives no bound on
copies of a quantum state or error tolerance at a particular finite cutoff. Absolute energy units,
the spatial circumference, the rotation normalization and access to
the appropriate spectral extrema are assumed.

## Lean verification and integration

The entry module imports the other 53 files transitively. Lean 4.24.0 checked
each module incrementally with `-j2 --trust=0 -DwarningAsError=true`.
The axiom reports for the main results contain only `propext`,
`Classical.choice` and `Quot.sound`. There is no new operator-theoretic
axiom. The preexisting project dependency is `GowdyOperator`. The
additional Mathlib objects needed in the partial local cache were

```
Mathlib.Topology.Algebra.Module.LinearPMap
Mathlib.Analysis.InnerProductSpace.LinearPMap
Mathlib.Analysis.Normed.Lp.lpSpace
Mathlib.Analysis.InnerProductSpace.l2Space
Mathlib.Analysis.Normed.Operator.Compact
```

For a sequential build, prefix each suffix below with `GowdySpectrum`,
then compile the unsuffixed `GowdySpectrum.lean` last.

```
Floor Square Bound Energy Inverse Extension Forward
Criterion Readout Split Map Limit Port Pairs Regular Entry SelfAdjoint
Positive Normal Chirp Canonical Site Diagonal Ground
Ladder Complete Circular Angular Occupation Balance Eigenbasis
Domain Resolvent Projection Measure Moments Discrete Compact Gap Core
Signed Physical Rebase Calibration Charges Edges Joint Clock
Estimator Noise Five Recovery Selector
```
