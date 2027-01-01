# The real cosine and sine pair

Theorems in `ADM.Gowdy.Weyl` implement the residual circle action at
one positive Gowdy frequency. Both real components are quantized. A
single complex Fourier label would conceal this two-coordinate action.

## Concrete Hilbert space

[Space](GowdyPairSpace.lean) takes \(H_2=L^2(\mathbb R^2,dx\,dy;\mathbb C)\).
The product ket \(x\otimes y\) is the function \((u,v)\mapsto x(u)y(v)\)
almost everywhere. Fubini proves the factorized inner product and
\(\|x\otimes y\|=\|x\|\|y\|\). The paired unit vacuum is \(h\otimes h\).

[Density](GowdyPairDensity.lean) proves that coherent products
\(W(q,p)h\otimes W(r,s)h\) span a dense subspace of the entire planar
Hilbert space. The argument reduces two-dimensional Fourier uniqueness to
the one-dimensional theorem. Rational frequencies give one common set of
full measure on which the inner slice transform vanishes. Continuity
extends this to every real frequency. [Gram](GowdyPairGram.lean) lifts
equal Gram families to a unitary. [Operator](GowdyPairOperator.lean)
constructs the tensor product of arbitrary one-mode unitaries, with

\[
 (A\otimes B)(x\otimes y)=Ax\otimes By.
\]

Strong convergence in each factor gives strong convergence on every
two-mode vector by `pair_tendsto`.

## Residual rotations

Write \(O_\theta(x,y)=(x\cos\theta+y\sin\theta,-x\sin\theta+y\cos\theta)\).
[Labels](GowdyPairLabels.lean)
proves preservation of the symplectic form and the Euclidean distance
when \(O_\theta\) acts simultaneously on positions \((q,r)\) and
momenta \((p,s)\). [Rotation](GowdyPairRotation.lean)
constructs a strongly continuous unitary circle action \(R(\theta)\)
with exact composition law, period \(2\pi\), fixed vacuum and covariance

\[
 R(\theta)\,[W(q,p)\otimes W(r,s)] =
 [W(q',p')\otimes W(r',s')]\,R(\theta),
 \quad (q',r')=O_\theta(q,r),\quad(p',s')=O_\theta(p,s).
\]

[Measure](GowdyPairMeasure.lean) proves planar Lebesgue measure
preservation by factoring rotations into shears.
[Pullback](GowdyPairPullback.lean) identifies the operator on **all**
vectors with \(R(\theta)f(x)=f(O_{-\theta}x)\) almost everywhere for
each fixed \(\theta,f\). The inverse angle in the pullback is essential.
The residual translation of a spatial harmonic of wave number \(n\)
uses \(\theta=n\delta\) for translation parameter \(\delta\). The identity
`translation_sign` verifies the convention by evaluating the real mode at
\(x+\delta\).

## What the symmetry forces

[Commute](GowdyPairCommute.lean) proves that if \(A\) and \(B\) implement
the same real canonical matrix \(M\), then \(A\otimes B\) commutes with
all residual rotations. Their product vacuum is radial, including its
complex phase, and covariance extends this fact to a total family.
[Independent phases](GowdyWeylProjective.lean) in the two factors are
allowed. Conversely, [Rigidity](GowdyPairRigidity.lean) proves that even
commutation with the quarter turn forces equality of the two classical
matrices. The converse uses injectivity of the coherent labels. It applies
to factorized implementers.

For the [positive-overlap choice](GowdyWeyl.lean), the paired vacuum
overlap is \(1/|\alpha|\). The [paired estimates](GowdyPair.lean) prove
\(0\le 1-1/|\alpha|\le|\beta|^2/2\), and summability of these deficits is
equivalent to square summability of the antilinear coefficients. The
phase-consistent two-time propagator also commutes with rotations and
satisfies exact composition and strong continuity. Its vacuum overlap
can have an extra phase.

These results handle one frequency pair. The global constraint requires
the simultaneous weighted action over frequencies. Its fixed vectors
can contain correlations between modes, so imposing invariance separately
on each pair would impose a stronger restriction.
