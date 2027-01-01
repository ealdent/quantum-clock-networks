# A directional component of the metric determines itself from its fine scales

This is a second test of the position law of [MovingGauge](MovingGauge.md), independent of the two-normal commutator in [HorizontalGauge](HorizontalGauge.md). It gives a precise answer for additive classical normal velocities and sets up a different, one-Hamiltonian test in [HorizontalGaugeKinetic](HorizontalGaugeKinetic.md).

## 1. The leading matrix noise

Use the charts, regularities and torus conventions of section 1 of HorizontalGauge. In particular \(d=4,8\), \(r\ge d+2,\ s\ge r+3\), \(h=g^{-1}\), \(q=RR^\top\) where \(R(x)=Dh(x)^\top A'(h(x))\). Write
\[
 m=2r+1,\quad t_n=2^{-n},\quad W_n F(x,u)=t_n^{-m/2}\Delta_{t_n u}^{r+1}F(x),\qquad
 S_j(X)=2^{-j}\sum_{n<2^j} X_n^2 .
\]
Write \(Z=\mathcal A(A)\) for the matrix chart variable and \(D_d=\sum_i\partial_i^d\), with its inverse zero on constants. Use the nine entries of \(Y=(D_d^{-1}Z)\circ h\). Conditional on the coordinate field before chart restriction, the entries are independent copies with one third the Fourier powers of the scalar \(Z\) in equation (4) of MovingGauge. Apply its equation (5) to individual entries and pair sums and polarize. After restriction, on a single conull set, at almost all \((x,u)\), for **every** matrix \(M\),
\[
 S_j\left(\sum M_{ij} W_n Y_{ij}\right)\longrightarrow
             \tfrac13 C(Dh(x)u)\,\|M\|_{\rm HS}^2.                                     \tag{1}
\]
The profile \(C\) is exactly the one there. In particular it is continuous, positive off zero and homogeneous of degree \(m\). The matrix in (1) may now depend on the entire sample, on \(x\) and on \(u\).

Here are details justifying the use of (1) for the nonlinear metric. The leading right chart derivative gives \(D_d A'=A'Z+H^{r-d+1}\), entrywise. Indeed the leading term of the truncated inverse times the actual frame is \(A^{-1}D_d A\), and all other factors have at most \(d-1\) derivatives. The smooth translate acts by left multiplication with an \(H^{s-1}\) field. For \(|\alpha|=r\) the operator \(L=\partial^\alpha D_d^{-1}\) has order \(p=r-d\). Its smooth homogeneous symbol away from zero satisfies
\[
 \langle k+\ell\rangle |L(k+\ell)-L(k)|
 \lesssim \langle\ell\rangle\langle k\rangle^p+\langle\ell\rangle^{p+1}.
\]
Use the gradient bound on \(|\ell|<|k|/2\) and the symbol bound otherwise. Thus \([L,A']Z\in H^1\) by convolution of an \(\ell^1\) sequence with an \(\ell^2\) sequence, since \(r-p-1=d-1>3/2\). It follows that
\[
 \partial^\alpha A'=A'\partial^\alpha D_d^{-1}Z+H^1.
\]
Under composition with \(h\) and smooth functions of the fields, the top derivatives obey the ordinary first derivative chain rule modulo \(H^1\). Indeed a remaining product contains at most \(r-1\) derivatives of each \(H^r\) factor. After one more derivative at most one factor is above \(r-2\), and that one is in \(L^2\). Terms involving derivatives of \(h\) have the extra regularity \(s\ge r+3\). Smooth approximations justify the weak identities.

To pass to differences, suppose \(\partial_u^r F=\sum b_i\partial_u^r Y_i+R_0\) with Lipschitz \(b_i\) and \(R_0\in H^1\). Write
\[
 \Delta_{tu}^{r+1} F(x)
 =t^r\int_{[0,1]^r}\Delta_{tu}\partial_u^r F(x+t(\textstyle\sum\theta_i)u)\,d\theta.
\]
The integral identity holds in \(L^2_x\) by smooth approximation. Freezing the coefficients at \(x\) and discarding \(R_0\) costs \(O(t^{r+1})\) in that norm, locally uniformly for bounded \(u\). The normalized errors are square summable in \(n\), hence tend to zero almost everywhere. Applied to \(F=q(v,v)>0,\ w=R^\top v\), for a smooth nowhere-zero vector field \(v\), this gives
\[
 W_n F=\sum_{ij}2w_iw_j W_nY_{ij}+o(1),\qquad
 W_n\log F=F^{-1}W_nF+o(1).
\]
Consequently the observed table of \(F\) is
\[
 \mathcal E_F(x,u)=\lim_j S_j(W_n F)= F(x)^2 C_0(Dh(x)u),
 \qquad C_0=4C/3.                                                            \tag{2}
\]
The statement is pathwise for each smooth choice of \(v\). The null set of pairs \((x,u)\) may depend on that choice. All six constant directions \(e_i,e_i+e_j\) for \(i<j\) suffice to recover the spatial tensor.

## 2. Reading the unknown amplitude

Let \(c_0\) be the Euclidean volume of \(\{u:C_0(u)<1\}\). For a table (2), take \(d(x)\) to be \(c_0\) divided by the volume of \(\{u:\mathcal E_F(x,u)<1\}\). Homogeneity and change of variables give
\[
 d(x)=|\det Dh(x)| F(x)^{6/m},\qquad
 D(x)=\frac m6\log d(x)=\log F(x)+\frac m6\log|\det Dh(x)|.
\]
For an actual measurable reading use \(d/(1+d)\), recover its continuous version by averaging on shrinking balls, then undo the bounded transform. A probability equivalent to Lebesgue measure on the lift can be used for spatial averaging. For example use constant positive densities on the period cubes, with the cube masses summable to one. Continuous targets are recovered everywhere.

A second pass on \(D\) has table \(C_0(Dh(x)u)\), because \(\log|\det Dh|\in H^{s-1}\) and by the log chain rule above. Its resulting score is \(D_2=(m/6)\log|\det Dh|\). Thus
\[
                        F(x)=\exp(D(x)-D_2(x)).                               \tag{3}
\]
Both passes are measurable, with arbitrary default values allowed when the input fails the defining limits. Only the first table is needed. One may feed its nonnegative square root as a sequence constant in \(n\). Values on a countable dense set of pairs suffice when they match the continuous table there. Use for each pair the first sample within distance \(1/k\) and pass to the limit. This also gives joint measurability in the sampled table and the pair. In particular, knowing the tail of all high differences determines the absolute level of the field.

## 3. Additive errors and classical flows

Every \(K\in H^{r+1/2}\) obeys
\[
 \sup_{|u|\le L}\sum_n\|W_n K(\cdot,u)\|_2^2
      \le C_{r,L}\|K\|_{H^{r+1/2}}^2.                                        \tag{4}
\]
At frequencies of size \(2^j\), Parseval and \(|e^{i\theta}-1|\le\min(2,|\theta|)\) bound the squared multiplier relative to the Sobolev weight by \(C 2^{-|j-n|}\). Sum the geometric majorant. This includes the endpoint. Such an error does not change any of the tables in (2). By (3), **two typical metrics differing by an \(H^{r+1/2}\) tensor coincide**. Use a single conull Borel set of metrics by testing the six readings and their measurable decoders, or by compact exhaustion of the conull chart sets. For the latter, restrict first to countably many charts, take compact subsets of arbitrarily large measure inside their good sets, then take their continuous metric images. Every image point retains a good presentation.

There is also a pathwise extension. Any smooth diffeomorphism \(\ell\) and smooth invertible matrix \(B\), even when chosen from the sample, give \(B(q\circ\ell)B^\top\) satisfying the same two-pass identities with \(h\circ\ell\). For this assertion one must justify changing coordinates in the finite differences. Almost surely \(q\in H^{r+\alpha}\) with \(\alpha=1/3\). This follows from the dyadic shell bound of HorizontalGauge section 2 for \(\bar q\) and the same splitting into low and high modes for composition with \(h\) and multiplication by \(Dh\), bounded at \(r,r+1\). In the integral formula above, lower terms of the chain rule are again \(H^1\). Freezing \(D\ell\) costs \(O(t)\) before the factor \(t^{-1/2}\). To compare the two arguments of a top derivative \(G\in H^\alpha\), the maps
\[
 x\mapsto\ell(x+t\sigma u),\qquad x\mapsto\ell(x)+t\sigma D\ell(x)u
\]
are \(O(t^2)\) apart uniformly for bounded \(u,\sigma\). The straight interpolation on lifts is \(C^1\)-close to \(\ell\), so has uniformly bounded inverse Jacobian and is a diffeomorphism for small \(t\). For frequencies up to \(t^{-2}\), use the integrated gradient bound \(O(t^2(t^{-2})^{1-\alpha})\). Higher frequencies cost \(O(t^{2\alpha})\) directly in \(L^2\). Thus the normalized error is \(O(t^{2\alpha-1/2})\), square summable on dyadic scales. The tangent lift \((x,u)\mapsto(\ell x,D\ell(x)u)\) preserves null sets. Multiplication by smooth matrices now follows by freezing coefficients. This proof uses a single regularity property of the sample and applies to every such choice of \(\ell,B\). There is no uncountable intersection of probability-one events.

Suppose at each fixed time a coupled metric has law absolutely continuous with respect to the original law and equals \(B(q\circ\ell)B^\top+K\) for \(K\in H^{r+1/2}\). The preceding argument forces \(K=0\) almost surely. If the correction is nonzero almost surely, the laws are mutually singular. Continuous paths permit a single exceptional set via rational times. In particular a classical normal prescription
\[
 \dot q=\mathcal L_X q+Yq+qY^\top+2 N K
\]
with spatially smooth \(X,Y\) continuous in time in the smooth topology and \(NK\) locally integrable in time in \(H^{r+1/2}\), reduces to \(NK=0\) almost everywhere whenever the marginals are absolutely continuous. Indeed the smooth affine transport propagator consists of such coordinate and frame changes, bounded on this Sobolev space on compact time intervals. Its variation-of-constants integral is precisely a continuous additive error of the above order. This includes smooth momenta producing velocities of this regularity but does not cover every function of a smooth momentum and a rough metric.

## 4. Variation of the original density

For \(q_\tau=q+2\tau NK\) with the same additive regularity, set \(P=R^{-1}(NK)R^{-\top}\) and \(M_\tau=(I+2\tau P)^{-1}\). For sufficiently small \(\tau\) the metric remains positive. The first derivative chain rule applied to \(\log\sqrt{\det q_\tau}\) gives the leading matrix \(M_\tau\) in (1). The extra highest derivative of \(NK\) has coefficient times \(W_n(NK)\) after freezing, hence contributes zero in the limit by (4). The table therefore becomes \(a_\tau C(Dh(x)u)\), \(a_\tau=\|M_\tau\|_{\rm HS}^2/3\). Its decoded density and first variation are
\[
 L_\tau=L\,a_\tau^{3/m},\qquad
 \dot L_0=-\frac4m\,N\operatorname{tr}(q^{-1}K)\,L,\qquad L=|\det Dh|.
\]
The parameter derivative is taken **after** the fine-scale limit. This is the value of the estimator off the original typical set. It need not integrate to one. A typical curve would also have to preserve the directional tables of \(q_\tau(v,v)\). Differentiating their required expression (2) and the log-volume table gives
\(4NK(v,v)/q(v,v)=(4/3)N\operatorname{tr}(q^{-1}K)\) for each direction. The six tests already force pure trace. The two-pass argument rules out even this residual freedom at the level of actual curves.

## 5. An infinitesimal test without any assumed flow

Work on the metric position space with a nonzero vector of finite norm and its Born law \(\nu\). Suppose \(w\in L^1(\nu)\) and a measurable velocity \(V\in L^1(\nu;H^{r+1/2})\) satisfy
\[
                     \int wG\,d\nu=\int D_VG\,d\nu
\]
on bounded smooth point cylinders with bounded first derivatives. Smooth finite Fourier smearings suffice by positive Fejér approximation in each argument, since the velocity controls the supremum norm. Such an identity is required by a symmetric infinitesimal transport generator on a domain containing those products with the vector. A known skew spatial or affine part may first be subtracted on a common domain.

Choose a countable dense set of \((x,u)\) for the six tests where (2) holds almost surely and \((\sum_n|W_nV(x,u)|^2)^{1/2}\in L^1(\nu)\). This follows from (4), Cauchy–Schwarz in \(x\), and Fubini on bounded sets of \(u\). Take the readings
\[
 G_j=(1+S_j(W_nF))^{-1},\qquad G_\infty=(1+\mathcal E_F)^{-1}.
\]
For a countable dense collection of thresholds avoiding atoms of each \(G_\infty\), finite intersections of \(G_\infty>b\) generate the metric Borel space modulo null sets by (3) and continuity. Approximate the event indicators by products of smooth transitions from zero to one applied to \((j+1)(G_j-b)\). The absolute derivative of each factor is bounded by
\[
 C (j+1)2^{-j/2}\left(\sum_n |W_n V(x,u)|^2\right)^{1/2},
\]
by Cauchy–Schwarz on the normalized differences and the denominator of \(G_j\). Thus the derivatives tend to zero in \(L^1(\nu)\). Test the identity on these products and then on their products with one fixed smooth bounded low observable. Bounded convergence and uniqueness of signed measures on a generating intersection system give \(w=0\) and \(D_VG=0\) almost everywhere for each low observable. Arctangents of the countably many metric coordinates at dense positions force \(V=0\) almost everywhere for this state. Hidden variables would give only conditional means unless their events can be tested as well.

## Verification boundary

The modules under namespace `ADM.MovingGauge.Horizontal.Tail` prove the finite covariance contraction and perturbation rules, measurable two-pass recovery, rigidity, dyadic summation and the singularity and absolute continuity consequences. See [Tape](HorizontalGaugeTape.lean), [Scale](HorizontalGaugeScale.lean), [Decode](HorizontalGaugeDecode.lean), [Covariance](HorizontalGaugeCovariance.lean), [Dyadic](HorizontalGaugeDyadic.lean) and [Singular](HorizontalGaugeSingular.lean). [Variation](HorizontalGaugeVariation.lean) verifies the matrix and density derivatives. [Gradient](HorizontalGaugeGradient.lean) and [Weak](HorizontalGaugeWeak.lean) verify the cylinder derivative estimate and measure-theoretic implication for a generating event family. The concrete nonlinear Fourier and Sobolev arguments, construction of that family, and application to the chart law are the written proofs above. The one-Hamiltonian obstruction in [HorizontalGaugeKinetic](HorizontalGaugeKinetic.md) addresses the distinct case of a rough metric multiplying momentum.
