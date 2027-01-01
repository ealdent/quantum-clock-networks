# Separating the geometric and scalar half-densities

Can the one-ray result be an artifact of keeping only the sum of two energies? Yes for the algebraic dimension, with a serious qualification for the physical interpretation.

Use the actual Lorentzian ADM test functions at [external lapse weight one half](HALF.md). Let \(v=\sqrt{\det q}\). Keep every negative metric-dilation weight and now measure
\[
Y_f=I[f\sqrt v],\qquad M_f=I[f\sqrt v\,u(\phi)]
\]
separately. The previous top generator was \(M_f+2\Lambda Y_f\). The nonzero gravitational potential, scalar gradients and all kinetic contractions remain in the operator on this enlarged domain. Each of those terms produces negative-weight factors.

## The enlarged domain is real

Assume any two strictly positive smooth profiles for \(\sqrt v\) and \(\sqrt v\,u(\phi)\) occur simultaneously. For \(u=m^2\phi^2/2+k\phi^4/24\), real \(m\) and \(k>0\), the [explicit construction](TwoProfile.lean) takes \(q=\operatorname{diag}(h^4,1,1)\) and solves \(u(\phi)=y/h\) on its positive branch. It only uses initial configurations. Neither the Einstein equations nor the constraints are imposed in this range calculation.

The [leading limit](TwoLeading.lean) and [polynomial continuation](TwoSigned.lean) show that sending the negative labels to zero and the two top profiles to any signed pair respects all identities of the actual tests. For a real constant \(c\), restrict the pair to \((h,ch)\). The resulting [map](TwoSurface.lean) \(R_c\) onto the half-density cylinder algebra \(P\) preserves multiplication and conjugation. The signed profiles used in the continuation need not be metrics. For \(X_f(h)=I[fh]\) the images of \(Y_f,M_f\) are \(X_f,cX_f\), respectively.

## Solving all the equations

* [Spatial symmetry alone](TwoSymmetry.lean) on this algebra forces every realization in a positive inner product space to kill the negative-label ideal, including the kinetic term and the structure shift on every test. The actual normal then acts inside the map as multiplication by \(M_f+2\Lambda Y_f\).
* For a linear map to **any** complex vector space annihilating all spatial images, the same vanishing follows by separating one putative nonzero image by a complex linear functional. The [normal equations](TwoBalance.lean) now read \(J(M_fp)=-2\Lambda J(Y_fp)\). Induction on insertions [proves descent](TwoFactor.lean) to \(R_{-2\Lambda}\).
* Let \(Q\) be the [Gaussian variance polynomial](HalfMoments.md). Then \(\Pi=Q R_{-2\Lambda}\) is onto \(\mathbb C[T]\). [Every joint linear solution](TwoPhysical.lean) is uniquely \(F\Pi\). Conversely every linear \(F\) works. The [kernel](TwoQuotient.lean) is precisely the algebraic span of normal and spatial images, including the structure images. No topological closure is taken.
* The quotient is a vector space. It cannot inherit pointwise multiplication, since \(\Pi Y_1=0\) and \(\Pi Y_1^2=T\). For nonzero \(\Lambda\), substituting \(M_f/(-2\Lambda)\) for \(Y_f\) in any cylinder polynomial gives the same answer on the quotient. At zero \(\Lambda\) every insertion of \(M_f\) is killed.

## Three distinct positivity questions

[TwoStates](TwoStates.lean) proves that every normalized square-positive joint scalar functional is a probability mixture of the above Gaussian moments, with all powers of \(T\ge0\) integrable. Every such mixture works. The moments need not determine the probability law uniquely.

A positive physical pairing can instead integrate \(\overline{\Pi p(T)}\Pi q(T)\) against a chosen law. For example the exponential law gives a dense, injective realization of the polynomial quotient. This pairing makes constraint images null on both legs. It differs from evaluating a single joint scalar functional on \(p^*q\).

Finally, **no** normalized joint scalar functional is positive on all pointwise nonnegative tests of smooth metrics. The [reciprocal test](RECIPROCAL.md) gives the contradiction from two spatial derivatives and one inequality. This includes the point \(T=0\) and every sign of \(\Lambda\). Thus retaining the two channels produces an infinite-dimensional joint quotient, yet it does not give a probability law on positive metrics or evidence for a clock in a finite-volume universe.
