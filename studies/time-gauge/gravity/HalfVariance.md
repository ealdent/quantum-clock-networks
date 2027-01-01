# Variance of a residual Gaussian half-density

Import `HalfVariance` and open `ADM.Quantum.HalfFock.Variance`.
The input is one signed residual half-density with the cylinder polynomial
algebra \(P\) and infinitesimal spatial action \(D_X\) from `HalfFock`.
The reduction to that input is a separate step.

## Positive, invariant moments and their quotient

Let \(B(f,g)=\mathrm{avg}(fg)\), \(X_f(h)=B(f,h)\) and let \(E\) be the
unit-covariance Gaussian functional. For every real \(a\),
\[
 m_a(p)=E[p(ah)],\qquad
 m_a(X_f p)=a^2m_a(d_f p),\qquad m_a(D_Xp)=0 .
\]
The scaling commutes with spatial transport. Each moment is normalized
and positive on pointwise nonnegative real polynomials, including at
\(a=0\). Wick recursion gives a unique polynomial \(Qp\) satisfying
\((Qp)(a^2)=m_a(p)\). This is a linear map. For example, \(QX_1=0\)
while \(Q(X_1^2)=t\), so it does not preserve products.

For \(B(f,f)=1\), define \(E_f p=d_f(X_f p)=p+X_f d_f p\).
The map \(E_f\) is bijective on actual polynomial functions. Simultaneous
induction for \((n+1)I+X_f d_f\) gives surjectivity by splitting each
linear factor into parallel and perpendicular pieces. Injectivity uses
the ordinary derivative of \(X_f p\) on lines, each of which passes
through \(X_f=0\). Thus
\[
 A_f p=X_f^2 E_f^{-1}p,\qquad Q(A_f p)=t\,Qp .
\]
The constant direction gives `liftVar`. Applying it repeatedly to 1
gives preimages of every monomial. Hence \(Q(P)=\mathbb C[t]\).

We **choose** uniform probability on \([0,1]\) for \(t=a^2\). We obtain
\[
 Jp(t)=m_{\sqrt t}(p),\qquad
 \langle Jp,Jq\rangle=\int_0^1\overline{m_{\sqrt t}(p)}m_{\sqrt t}(q)\,dt .
\]
This normalized positive semidefinite form kills all spatial shifts on
either leg. Its radical is exactly \(\ker Q\), since a polynomial vanishing
almost everywhere on this interval vanishes everywhere. The quotient
has dense injective image in \(L^2([0,1],dt)\) by polynomial density.
The interval lemmas come from the general scalar measure construction
in `ChernHilbertSpectrum`. No Chern–Simons observable enters this model.

## A measurable observable, with exact probabilities

Multiplication by \(t\) gives a bounded self-adjoint operator \(V\) of
norm one, spectrum \([0,1]\), and no eigenvectors other than zero.
Every normalized direction gives the same action \(VJp=JA_f p\).
The indicator multipliers are orthogonal projections, weakly countably
additive with first moment \(V\). The normalized polynomial preparations
\(\sqrt{2n+1}\,A_1^n 1\) have cumulative Born probabilities
\[
 \Pr_n(t\le b)=b^{2n+1}\quad (0\le b\le 1).
\]
Every interior threshold distinguishes all these distributions.
At \(b=1/2\) the first two probabilities are \(1/2\) and \(1/8\).
The preparations are different states. Their index has no time
interpretation built into this construction.

## Which identities survive before the quotient?

* The commutators \([D_X,A_f]\) vanish after applying \(J\). No polynomial
  endomorphism realizing \(V\) can commute strongly with every \(D_X\).
  In fact every spatially invariant polynomial is constant. A lift
  commuting on the vacuum would have to take 1 to an invariant
  polynomial representing the nonconstant function \(t\).
* For the rigidity proof, a cylinder has only finitely many smearing
  labels. If it is invariant, its null derivative directions are closed
  under half-density transport. Applying the product rule with sine
  and cosine gives all multiples of every direction orthogonal to a
  finite enlarged list. Each real component of its differential is a
  smooth gradient \(F\). If \(F\ne0\), choose \(w=(uF)^2\) taking both
  zero and positive values. Some nonzero polynomial \(q\) makes
  \(k=q(w)\) orthogonal to the entire finite list. Testing with
  \(k(kF)\) forces \(kF=0\). Intermediate values of \(w\) would then
  provide infinitely many roots of \(q\). Thus every differential is zero.
* No lift is symmetric even against the original Gaussian vacuum.
  At \(t=1\) it must preserve expectation, so symmetry would fix 1.
  The moment at \(t=0\) rules this out. Even an arbitrary polynomial
  multiplication operator cannot represent \(V\). Physical symmetry
  holds for the new pairing.

## Phase diagnostic

The two oppositely signed phase insertions have vacuum overlap
\(\exp[-t\,\mathrm{avg}((f-g)^2)/2]\) at each variance. For a nonzero
profile \(f\), inserting the phase before the moment sends \(X_f\)
to \(-it B(f,f)\exp[-t B(f,f)/2]\), nonzero for almost every
variance despite \(JX_f=0\). No map of physical vectors reproduces
those insertions on all tests. The overlap alone therefore gives no
unitary physical clock. The construction assumes the chosen variance
law and does not derive uniqueness of the rigging or a solution of
unreduced gravity.
