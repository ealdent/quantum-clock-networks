# The one-mode Weyl implementer

All results live in `ADM.Gowdy.Weyl`. They apply to every real matrix
\(M=\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)\) with
\(ad-bc=1\), including the positive-frequency rescaled transfer in
[GowdyUVStep](GowdyUVStep.lean). For the scaled mode, the canonical
dimensionless plane is obtained by multiplying both \(y\) and \(v\)
by \(\sqrt{k}\). This common factor leaves \(M\) unchanged.

## Hilbert-space result

On \(H=L^2(\mathbb R,dx;\mathbb C)\), the inner product is linear in the
second argument. In units with \(\hbar=1\), put

\[
 W(q,p)f(x)=e^{ip(x-q/2)}f(x-q),\qquad
 h(x)=\pi^{-1/4} e^{-x^2/2}.
\]

[Action](GowdyWeylAction.lean) constructs these complex unitary Weyl maps
on equivalence classes and proves the multiplication phase
\(e^{i(pr-qs)/2}\) for the ordered pair \((q,p),(r,s)\).
[Gaussian](GowdyWeylGaussian.lean) proves the vacuum formula and unit norm.
The main [unitary theorem](GowdyWeyl.lean) gives a surjective complex
linear isometry \(U_M\) satisfying

\[
 U_M W(q,p)= W(aq+bp,cq+dp) U_M,\qquad
 \langle h,U_M h\rangle=\sqrt{1/|\alpha|},\qquad
 \alpha=(a+d+i(c-b))/2.
\]

The Lean names are `covariance`, `vacuum_positive` and `vacuum_overlap`.
The squared modulus is \(1/|\alpha|\).

## Construction and checks

* [Density](GowdyWeylDensity.lean) reduces Fourier uniqueness for
  integrable complex densities to characteristic functions of finite
  positive measures. Even just the modulations of an almost everywhere
  nonzero vector span a dense subspace.
* Put \(u=1/(a^2+b^2)>0\) and \(s=(ac+bd)/(a^2+b^2)\). The squeezed
  Gaussian \((u/\pi)^{1/4}\exp((-u+is)x^2/2)\) has Weyl coefficient
  \(\exp(-(u q^2+(p-sq)^2/u)/4)\). [Step](GowdyWeylStep.lean) proves
  that evaluating this at \(M(q,p)\) gives the vacuum coefficient.
  [Overlap](GowdyWeylOverlap.lean) evaluates the fourth power of the
  vacuum overlap modulus. It equals \(4u/((1+u)^2+s^2)\).
  The nonzero overlap fixes the phase. [Gram](GowdyWeylGram.lean)
  extends the resulting correspondence of total Weyl families,
  including any linear dependencies, to a unitary on all of \(H\).
* [Fourier](GowdyWeylFourier.lean) identifies the quarter turn
  \(J(q,p)=(p,-q)\) with the normalized transform having kernel
  \((2\pi)^{-1/2}e^{-itx}\), and proves the opposite sign for its
  inverse. The Lebesgue integral formulas hold on the dense linear
  span of coherent Gaussians. The operators extend to all of \(L^2\).
* [Lower](GowdyWeylLower.lean) constructs
  \(B(a,k)f(x)=|a|^{-1/2}e^{ikx^2/2}f(x/a)\) for \(a\ne0\).
  [Factor](GowdyWeylFactor.lean) gives an explicit second realization.
  If \(b=0\), take \(B(a,c/a)\). Otherwise take
  \(B(b,d/b)\mathcal F B(1,a/b)\). In either case multiplying by the
  conjugate phase of the vacuum overlap gives exactly \(U_M\).
* [Schur](GowdyWeylSchur.lean) proves that every bounded complex linear
  operator commuting with all the Weyl operators is scalar. The argument
  uses the adjoint, Fourier uniqueness and Fubini.
  [Projective](GowdyWeylProjective.lean) derives uniqueness up to a
  scalar phase, exact inversion and composition up to phase.
* [Strong](GowdyWeylStrong.lean) and [Continuity](GowdyWeylContinuity.lean)
  prove strong continuity for all Weyl parameters and all determinant-one
  matrices, including joint convergence with a varying Hilbert vector.
  [Evolution](GowdyWeylEvolution.lean) uses one fixed reference time to
  obtain a jointly continuous propagator \(V(t)V(s)^{-1}\) for the exact
  scaled Gowdy transfer at positive times, with an exact composition law.
  This choice can change the phase of an individual two-time overlap.
* [Deficit](GowdyWeylDeficit.lean) proves for
  \(w=|\alpha|^{-1/2}\) and \(\beta=(a-d+i(c+b))/2\) that
  \(0\le1-w\le|\beta|^2/4\). If \(w\ge1/2\), then
  \(|\beta|^2\le64(1-w)\). Thus \(\sum(1-w_j)\) converges exactly when
  \(\sum|\beta_j|^2\) converges. Allowing arbitrary phases cannot improve
  this condition.

The one-mode theorems alone do not construct an infinite tensor product,
impose the residual gauge constraint or identify a unique physical vacuum.
No choice of a multiplicative phase on the full symplectic group is used.
