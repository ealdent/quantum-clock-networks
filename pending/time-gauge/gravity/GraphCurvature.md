# When two normal operators can act on the constant

For the scalar positive-metric law in [GraphKinematics](GraphKinematics.md), take real smooth lapses \(N,M\), fixed \(\kappa\ne0\), and the classical curvature potential
\[
 V_M=\int Mv\left(2\Lambda-R(q)+U(\phi)
                  +\tfrac12 q^{ij}\partial_i\phi\,\partial_j\phi\right)dy .
\]
Use a real polynomial \(U\), or omit both matter terms and the scalar altogether. Here \(dy\) is normalized volume on the coordinate three-torus and \(v=\sqrt{\det q}\). As in (6)–(7) of that note, \(H_N\) denotes the symmetric operator on the test range \(JD\). Write \(V_M\) also for the Hilbert vector obtained by applying this multiplier to \(1=J1\).

**Theorem.** For this law and ordering,
\[
 V_M\in\operatorname{Dom}H_N^*
 \quad\Longleftrightarrow\quad
 V_M\in\operatorname{Dom}\overline H_N
 \quad\Longleftrightarrow\quad NM\equiv0 .
 \tag{1}
\]
For any choices of self-adjoint extensions \(A_N,A_M\),
\[
 1\in\operatorname{Dom}(A_N A_M)
 \quad\Longleftrightarrow\quad NM\equiv0,
 \qquad A_N A_M1=V_NV_M \quad\text{when defined}.
 \tag{2}
\]
The same result holds for the closed minimal operators. Thus the constant belongs to no squared normal domain for a nonzero lapse. Disjoint open sets of nonzero values suffice for (2), even when their boundaries touch. No conclusion here concerns a general real multiplier in place of the classical potential, or a different metric law.

[GraphCurvature.lean](GraphCurvature.lean) proves the abstract domain implications, including the link to the Hilbert adjoint and the product of two extensions. The local sample estimates, distributional identities and torus integrals used to instantiate those results are proved below outside Lean.

## 1. Approximants supported where the inner lapse is nonzero

Write \(b=q^{-1}\) and use \(\partial\) for coordinate derivatives on the torus. The integrand with \(M\) removed is a polynomial \(P\) in the list
\[
 Z=(q,b,v,\partial q,\partial^2q,\phi,\partial\phi).
\]
Indeed \(\Gamma^i_{jk}\) is a sum of \(b\partial q\) terms and \(\partial b=-b(\partial q)b\). The separate entries \(b,v\) in the list avoid taking inverses or square roots of arbitrary cylinder arguments.

For each \(n\ge0\) use a uniform grid with \(r=n+1\) cells per axis. For each cell center \(y_j\) with \(M(y_j)\ne0\), choose a nonnegative smooth unit-mass kernel \(\eta_j\) supported in a ball of radius at most \(1/r\) about that center, with the closed ball inside \(\{M\ne0\}\). The radii may be arbitrarily small. Define
\[
 Z_j=\int\eta_j Z\,dy,\qquad
 f_n=r^{-3}\sum_{j:\,M(y_j)\ne0} M(y_j)P(Z_j).
 \tag{3}
\]
Averages of derivatives in \(Z_j\) are implemented by integrating the derivatives onto \(\eta_j\) with the corresponding signs. Each resulting entry is an ordinary local average in \(D\), including averages of \(b,v\) themselves. Thus \(f_n\) is a real polynomial in generators supported inside \(\{M\ne0\}\). These generators use only the fixed grid, lapse and kernels.

For a test \(a\in D\) put \(h_a=\kappa\mathcal A_q(N)\partial_{\rm field}a\), the metric and optional scalar variation in (6) of [GraphKinematics](GraphKinematics.md). The recovered spatial coordinate \(g\) stays fixed. Then \(\Gamma_N(f_n,a)=Df_n[h_a]\), by the chain rule and symmetry. Define
\[
 d(a)=DV_M[h_a].
\]
Complex variations use complex linear extension. On each chart of the mixture, \(Z\) and \(DZ[h_a]\) have sup and Lipschitz bounds polynomial in the two center bounds, for every fixed \(a\). To see this, the samples have such bounds in \(C^{2,1}\) by (3)–(4) of [GraphKinematics](GraphKinematics.md), the chain rule and the bounded collars. The same holds for \(h_a\) by the local profiles, their polynomial derivative bounds and the bounded factors depending on \(g\). In \(DZ[h_a]\) the inverse and volume terms are \(-b(h_a)_q b\) and \(v(b:(h_a)_q)/2\). All derivative slots differentiate the variation itself through order at most two.

In each retained cell the difference between \(Z_j\) and \(Z(y_j)\) is at most \(\operatorname{Lip}(Z)/r\). The same estimate holds for the varied lists, with the derivatives on the fields in this estimate. The grid quadrature error for a Lipschitz function \(F\) is at most \(\sqrt{3}\pi\operatorname{Lip}(F)/r\). Apply these estimates to \(MP(Z)\) and \(M DP(Z)DZ[h_a]\), using polynomial bounds for the first two derivatives of \(P\) on the convex hull of the sampled range. At omitted centers both exact integrands vanish. With \(C_{ij,a}\) a polynomial bound in the chart constants,
\[
 |f_n-V_M|+|V_N f_n-V_N V_M|+|\Gamma_N(f_n,a)-d(a)|
 \ \le\ C_{ij,a}/(n+1).
 \tag{4}
\]
No inverse radius enters this bound. The \(V_N\) factor has the same type of moment bound from the original sample. For each estimate one may take the countable supremum of the observed errors times \(n+1\) as the measurable envelope on the observation space. Its lift is bounded by the chart constant and so it has every finite moment. This step avoids using hidden chart labels as observed functions. The resulting \(L^2\) limits give \(\texttt{Positions.Variation}\), with potential limit \(V_N V_M\), by [GraphCurvatureApprox](GraphCurvatureApprox.lean).

Suppose \(NM\equiv0\). Every generator used in (3) has kinetic pairing zero against every test because its profile is supported where \(N=0\). The biderivation identity gives the same property for \(f_n\). Consequently \(H_N Jf_n=V_N Jf_n\) by testing against the dense algebra. Passing to the two limits in (4) proves
\[
 (V_M,V_N V_M)\in\operatorname{graph}(\overline H_N).
 \tag{5}
\]
This proves the sufficient direction without any assumption that the differentiated potential belongs to the original position algebra.

## 2. The derivative seen by metric Fourier tests

The actual variation, including all lower-order terms, is needed for the next estimate. Denote the metric component of \(\kappa\mathcal A_q(N)\partial_{\rm field} V_M\) by \(X\), using the integrated Euler derivative. Then
\[
 \begin{split}
 X=\kappa N\bigg[&
 M\left(\operatorname{Ric}-\tfrac14 Rq\right)-\nabla^2 M
 -\tfrac{M}{4}\left(2\Lambda+U(\phi)\right)q\\
 &+M\left(\tfrac18|d\phi|_q^2 q-\tfrac12 d\phi\otimes d\phi\right)\bigg].
 \end{split}
 \tag{6}
\]
Indeed the scalar curvature variation is
\(\delta R=-\operatorname{Ric}^{ij}\delta q_{ij}+\nabla_i\nabla_j(\delta q)^{ij}-\Delta_q\operatorname{tr}_q\delta q\),
where the indices on the variation are raised after varying. This follows by inserting
\(\delta\Gamma^i_{jk}=\tfrac12 b^{il}(\nabla_j\delta q_{lk}+\nabla_k\delta q_{lj}-\nabla_l\delta q_{jk})\)
in \(\delta\operatorname{Ric}_{jk}=\nabla_i\delta\Gamma^i_{jk}-\nabla_k\delta\Gamma^i_{ji}\).
Integrating twice on the torus, the metric gradient of \(-\int MvR\), with indices lowered and divided by \(v\), is
\(M(\operatorname{Ric}-Rq/2)+q\Delta_q M-\nabla^2 M\).
Subtracting half its trace times \(q\) gives the first two terms in brackets in (6). Differentiating \(v\) and \(b\) gives the other terms. The formulas extend from smooth fields and variations to \(C^2\) by mollification in \(C^2\), since a fixed positive field has a strictly positive minimum eigenvalue. No scalar Euler derivative enters a test depending only on \(q\).

For a constant linear probe \(\ell\) on metric components and integer \(k\ne0\), let
\[
 u_n=\int e^{-in k\cdot y}\ell(q(y))\,dy,\qquad
 d(u_n)=\int e^{-in k\cdot y}\ell(X(y))\,dy.
 \tag{7}
\]
The second identity uses the symmetry of \(\mathcal A_q(N)\). Each \(u_n\) is an unnormalized complex test in \(D\). To display the principal coefficient, set
\[
 D_q(T,H)=\tfrac12(HbT+TbH-(b:H)T-(b:T)H),\qquad
 S_q(T,H)=D_q(T,H)-\tfrac14(b:D_q(T,H))q .
 \tag{8}
\]
Here \(T\) is a metric increment and \(H\) carries the two spatial derivative indices. Substitution in \(\partial_i\Gamma^i_{jk}-\partial_k\Gamma^i_{ji}\) gives \(D_q\) on a rank-one array of second jets \(T\otimes H\). Thus the order-two part of (6) acts as \(\kappa NM S_q(T,H)\). All other terms involve at most first spatial derivatives of the sampled fields. [GraphKinematicsPrincipal](GraphKinematicsPrincipal.lean) checks the contraction and the identity \(S_q(T,q)=-T/2\).

## 3. A fourth-order Fourier estimate for the contracted curvature

Use material coordinates \(x\) and write
\[
 Q(x)=q(gx),\quad w(x)=|\det Dg(x)|,\quad
 \varphi(x)=k\cdot g(x),\quad s(x)=|D\varphi(x)|^2,\quad
 z_i=e^{-i\varphi(p_i)} .
\]
The phase is taken modulo \(2\pi\). Its differential is globally defined and \(s\) is bounded below by \(|k|^2/\|Dg^{-1}\|_\infty^2>0\). Write \(d^3x\) for **unnormalized** material Lebesgue measure, \(c_0'=(2\pi)^{-3}\), and \(\Delta\) for the flat material Laplacian. In this section the positions \(p_i\), colors \(\sigma_i\), sizes \(c_i\) and marked input \(h\) are those in (3) of [GraphKinematics](GraphKinematics.md).

### Regularity and the finite measure

Write \(Q(x)=F(x,h(x))\) with the smooth-enough fiber map from (4) of that note, including the matrix exponential and the physical tensor congruence. Put \(T_i=D_uF(p_i,h(p_i))e_{\sigma_i}\). Entrywise,
\[
 \begin{split}
 Q&\in C^{2,1}\cap W^{5,1},\qquad W=\Delta^2 Q\in W^{1,1},\\
 \Delta W&=-96\pi\sum_i c_i T_i\,\delta_{p_i}+R_Q\,d^3x,\qquad R_Q\in L^1 .
 \end{split}
 \tag{9}
\]
The scalar pulled back to \(x\), when present, has the same function-space bounds. For a cut-off \(|x|^3\) cusp the derivatives of orders \(j\le5\) are locally \(O(|x|^{3-j})\) near zero, and the boundary terms in taking weak derivatives vanish through order five. The three Laplacians give \(12|x|\), \(24/|x|\), then \(-96\pi\delta_0\), plus smooth terms away from zero. The sums converge by \(\sum_i c_i<\infty\). In the chain rule for \(\Delta^3F(x,h(x))\) the only sixth derivative term is \(D_uF\,\Delta^3h\). In all other products at most one derivative has order above three. The high one lies in \(L^1\), and through order three the factors are bounded. This calculation can be made first for a mollified \(h\). Its derivatives through order five converge in \(L^1\), those through order three are uniformly bounded and converge almost everywhere, and its third Laplacian converges weakly as a measure with bounded total variation. Uniform convergence of the coefficient of this measure gives (9). These estimates, including the \(L^1\) remainders and \(\sum_i c_i\|T_i\|\), are bounded by polynomials in the chart constants.

We will use the following elementary oscillatory estimate. For \(a\in W^{j,1}\), \(0\le j\le5\),
\[
 n^j\int a e^{-in\varphi}\,d^3x=o(1),
 \qquad
 \left|n^j\int a e^{-in\varphi}\,d^3x\right|
 \le C_{g,k,j}\|a\|_{W^{j,1}}.
 \tag{10}
\]
Integrate by parts \(j\) times with \(D\varphi/s\) to leave a fixed \(L^1\) amplitude. The final integral tends to zero after substituting \(y=gx\) and approximating that amplitude, with Jacobian, in \(L^1\) by trigonometric polynomials. The bound uses derivatives through \(j\) of \(D\varphi/s\), polynomially controlled for each fixed \(k\). Throughout, \(o(1)\) denotes convergence for a fixed sample. Only the bounds are needed uniformly in \(n\).

Applying \(\Delta^3\) to \(w s^{-3} e^{-in\varphi}\) gives the leading term \(-n^6 w e^{-in\varphi}\). The remaining terms have powers \(n^j\), \(j\le5\), with coefficients smooth enough for (10) after multiplication by \(Q\). By (9)–(10),
\[
 n^6 u_n=\sum_i f_i(k)\ell(T_i) z_i^n+o(1),\qquad
 f_i(k)=96\pi c_0' c_i w(p_i)s(p_i)^{-3}>0 .
 \tag{11}
\]

### Moving two derivatives without assuming a sixth derivative measure

Let \(Y(x)=w(x)\ell(X(gx))\). Use \(B(x)=Dg(x)^{-1}\), taking physical vectors to material vectors. In changing physical second derivatives to material ones, the leading map on the derivative indices is \(H\mapsto B^\top H B\). Terms differentiating \(B\) use only first derivatives of \(Q\). With sums over material indices \(a,b\) and independent metric components \(\alpha\), we obtain
\[
 Y=\sum_{ab\alpha} C^{ab}_\alpha\,\partial_{ab} Q_\alpha+E,\qquad
 \sum_{ab\alpha} C^{ab}_\alpha T_\alpha H_{ab}
 =w\kappa(NM)\circ g\,\ell\big(S_Q(T,B^\top H B)\big).
 \tag{12}
\]
The right side is understood as the product \(w\kappa\,((NM)\circ g)\) times the probe. The coefficients are symmetric in \(a,b\). They belong to \(C^{2,1}\cap W^{5,1}\), since they involve sample values and smooth coordinate factors. The remainder \(E\) involves at most first jets and belongs to \(W^{4,1}\). Indeed, in differentiating a function of first jets four times, at most one differentiated factor reaches order four or five in the original field. Similarly \(Y\in W^{3,1}\). All these norms have polynomial chart bounds.

In distributions,
\[
 \Delta^2Y=\sum_{ab\alpha} C^{ab}_\alpha\,\partial_{ab}W_\alpha+R_Y,\qquad
 R_Y\in L^1 .
 \tag{13}
\]
In a product term where \(j=1,2,3,4\) derivatives land on \(C\), \(6-j\) land on \(Q\). For \(j=1,2\) the \(C\) factor is bounded and the \(Q\) derivative integrable. For \(j=3,4\) the \(Q\) factor is bounded and the \(C\) derivative integrable. This gives the \(L^1\) bound including \(\Delta^2 E\). For rigor one can mollify \(C,Q\) separately. Each error product converges in \(L^1\) by convergence of the integrable factor and bounded almost-everywhere convergence of the other. The leading term converges against a test \(\psi\) as
\(\int W_\alpha\,\partial_{ab}(C^{ab}_\alpha\psi)\,d^3x\),
using \(W_\alpha\in L^1\) and \(C\) convergence in \(C^2\). In particular (13) uses **no** measure assumption for the individual \(\partial_{ab}W_\alpha\).

Write \(e_n=e^{-in\varphi}\), \(A=s^{-2}\) and \(L^{ab}_\alpha=A C^{ab}_\alpha\). Apply \(\Delta^2\) to \(A e_n\). The leading term is \(n^4 e_n\), and the lower powers \(n^j\), \(j\le3\), are handled by \(Y\in W^{3,1}\) and (10). Transfer the two remaining derivatives in (13) to the test. This gives
\[
 \begin{split}
 n^4\int Y e_n\,d^3x
 &=\sum_{ab\alpha}\int W_\alpha\partial_{ab}(L^{ab}_\alpha e_n)\,d^3x+o(1)\\
 &=-n^2\sum_\alpha\int W_\alpha K_\alpha e_n\,d^3x+o(1),\\
 K_\alpha&=\sum_{ab}L^{ab}_\alpha\partial_a\varphi\,\partial_b\varphi .
 \end{split}
 \tag{14}
\]
The powers \(n^1,n^0\) in the second line have amplitudes in \(W^{1,1},L^1\), respectively, since \(L\in C^2\) and \(W\in W^{1,1}\). The same observation, now on applying \(\Delta\) to \((K_\alpha/s)e_n\), yields
\[
 -n^2\int W_\alpha K_\alpha e_n\,d^3x
    =\int (K_\alpha/s)e_n\,d(\Delta W_\alpha)+o(1).
 \tag{15}
\]
The test here is \(C^2\), admissible by smooth \(C^2\) approximation. The two minus signs arise from differentiating the phase twice in each of (14) and (15).

Finally \(B^\top D\varphi=k\) in column convention, so by (12)
\[
 \sum_\alpha (K_\alpha/s)T_\alpha
 =s^{-3}w\kappa\,((NM)\circ g)\,\ell\big(S_Q(T,k\otimes k)\big).
\]
Insert (9) into (15), use (10) for the integrable piece and restore normalized volume. For \(y_i=gp_i\),
\[
 n^4 d(u_n)=
 \sum_i f_i(k)\big[-\kappa N(y_i)M(y_i)\big]\,
     \ell\big(S_{q(y_i)}(T_i,k\otimes k)\big)z_i^n+o(1).
 \tag{16}
\]
Replacing \(k\) by \(-k\) in (11) and (16) replaces \(z_i\) by \(z_i^{-1}\) with unchanged amplitudes.

For clarity, each of the four scaled sequences is bounded by a polynomial in chart constants, for fixed probes and lapses. Indeed the bounds for (11) use the total variation in (9) and at most \(\|Q\|_{W^{5,1}}\). For (14)–(16) they use \(\|Y\|_{W^{3,1}}+\|R_Y\|_1\), \(\|W\|_{W^{1,1}}\|C\|_{C^2}\) and \(\|\Delta W\|_{\rm TV}\|C\|_\infty\), multiplied by smooth coordinate bounds from (10) and derivatives of \(s^{-1}\). Derivatives through order 12 of the spatial map and the bound on \(Dg^{-1}\) suffice for all these factors. Both coefficient series are absolutely summable by \(\sum_i c_i<\infty\). As in (4), a measurable envelope \(B_0\) is the supremum over the four observed scaled sequences and all \(n\). It has every finite moment. Thus \(|Ja|B_0^2\in L^2\) for every fixed test \(a\).

## 4. Why overlap is impossible

Here is the domain implication in detail. Almost surely for each of the finitely many rays below, the \(z_i\) are pairwise distinct by the spatial quasi-invariance argument in §2 of [GraphKinematics](GraphKinematics.md). Call the coefficients in (11) and (16) \(a_i,b_i\), respectively, for one fixed ray and probe.

Suppose \(V_M\in\operatorname{Dom}H_N^*\). By symmetry, (4) and the defining form of \(H_N\), there is \(r\in L^2\) with
\[
 \langle r,Jt\rangle=\int d(t)\,d\mu
 \qquad(t\in D),\quad r=H_N^*V_M-V_N V_M .
\]
The map \(d\) is a derivation in its test input since \(h_{pt}=p h_t+t h_p\) at a fixed configuration. Therefore if \(J(pt_n)\to0\) strongly for each fixed \(p\in D\), then
\[
 \int (Jp)d(t_n)\,d\mu
   =\langle r,J(pt_n)\rangle-\int (Jt_n)d(p)\,d\mu\longrightarrow0 .
 \tag{17}
\]
Only the first variation was used here.

For a fixed integer offset \(m\ge0\) take \(t_n=n^{10}u_{-n}u_{n+m}\), with \(t_0=0\). For \(n>0\), \(|Jt_n|\le B_0^2/n^2\) and \(|d(t_n)|\le2B_0^2\). Thus (17) applies. The offset multipliers \((n/(n+m))^6\) for values and \((n/(n+m))^4\) for responses tend to one and are bounded by one. The Leibniz rule and the two ray expansions give the sample Cesàro limit
\[
 \frac1L\sum_{n=0}^{L-1}d(t_n)\longrightarrow
    2\sum_i a_i b_i z_i^m .
 \tag{18}
\]
In the product of the absolutely summable series, distinct phases make every off-diagonal mean vanish. The bounded errors tending to zero also vanish in the mean. The envelope gives convergence in \(L^2\). By (17) and density the right side vanishes almost surely, simultaneously for every \(m\). Multiplying by \(z_j^{-m}\) and averaging in \(m\) now gives \(a_j b_j=0\) for every mark \(j\). [GraphCurvatureModes](GraphCurvatureModes.lean) constructs the offset carriers from the two unshifted rays. The correlation and extraction are [Mode.detect](GraphKinematicsDetect.lean).

Use the finite families \(k=e_i+e_j\) and \(\ell(T)=T_{ab}+T_{cd}\), with repeated entries allowed. At a fixed mark with \(T\ne0\) and \(N M\ne0\), (11) and (16) would give
\[
 \ell(T)\ell(S_q(T,k\otimes k))=0
\]
for every such pair. If \(\ell(T)\ell(U)=0\) for every probe, the repeated entries first give \(T_{ab}U_{ab}=0\) separately. Pairing a nonzero entry of \(T\) with each remaining entry then gives \(U=0\). Thus \(S_q(T,k\otimes k)=0\) for every listed ray. The dyads span the symmetric matrices, by subtraction of their diagonal parts. Linearity gives \(S_q(T,q)=0\), contradicting \(S_q(T,q)=-T/2\). This is [Curvature.inject](GraphKinematicsAngles.lean).

At each material point the derivative of the map from the marked input to all observed metric and optional scalar entries is invertible. Its metric projection therefore has rank six. At least one color has nonzero metric derivative, and for that same color the derivative remains nonzero on a neighborhood. Every color is dense. It follows that any nonempty open set of physical points where \(NM\ne0\) contains a mark with \(T_i\ne0\), including when some colors move only the scalar at some points. This contradicts (18). The formal density argument in [GraphCurvatureMarks](GraphCurvatureMarks.lean) takes the color fields \(y\mapsto D_uF(g^{-1}y,h(g^{-1}y))e_c\), the nonzero scales \(f_i(k)\), and the frozen frames of \(q(y_i)\) with their true inverses. Pointwise evaluation and \(d\) from (4) supply the same sector on every ray. All marked quantities can be taken on observation space because \(g\) and the observed fields are recovered there. Alternatively the color derivatives at a point are limits along dense marks of that color, whose individual amplitudes follow by the normalized fourth difference in §2 of [GraphKinematics](GraphKinematics.md), dividing by \(c_i|Dg^{-1}(y_i)e|^3\) and retaining the tensor entries.

We have proved the necessary condition \(NM\equiv0\). Together with (5) and the graph inclusions \(\overline H_N\subset A_N\subset H_N^*\) it proves (1). Since \(A_M1=V_M\), it proves (2) as well. No second application of a normal was used to establish necessity. The weak two-normal obstruction in §6 of [GraphKinematics](GraphKinematics.md) remains a separate statement.
