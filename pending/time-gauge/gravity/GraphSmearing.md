# Which two-point smearings act on the constant?

The direction of the attempted repair matters. Spatial point splitting removes the singular term for each fixed separation. It need not recover the commutator, even in a weak limit. Here is an exact test in the [marked metric representation](GraphKinematics.md) with [curvature and optional matter](GraphCurvature.md).

For a smooth real kernel \(F(x,y)\) on two copies of the torus, define a linear row \(L_F\) by superposition from
\[
 L_{N\otimes M}(p)=\langle V_M,H_N Jp\rangle .
\]
This determines a continuous map on smooth kernels for each \(p\). Indeed \(V_M\) is bounded in \(L^2\) by \(C\|M\|_\infty\) and the graph estimates bound \(H_N Jp\) by \(C_p\|N\|_{C^{34}}\). An absolutely summable real trigonometric tensor expansion with this weight follows by repeated integration by parts in both variables. The explicit formula below is independent of the expansion.

Form the values
\[
 A(x)=F(x,x),\qquad B_i(x)=\partial_{y_i}F(x,x),\qquad
 C_{ij}(x)=\partial_{y_i}\partial_{y_j}F(x,x)
\]
where the derivatives are taken **before** restriction to the diagonal. Then
\[
 \boxed{\quad L_F(p)=\langle Z_F,Jp\rangle\ \text{for some }Z_F\in L^2
       \text{ and all }p\quad\Longleftrightarrow\quad A=B=0.\quad}       \tag{1}
\]
The criterion concerns existence of a Hilbert vector for the summed weak row. It does not require each separate product to exist. Choosing \(F=N\otimes M-M\otimes N\) gives [the shift test](GraphSkew.md). For a symmetric kernel, \(2B=dA\), so vanishing on the diagonal suffices.

## Proof

Let \(\mathcal V\) be the potential integrand, \(V_M=\int M\mathcal V\). Equations (4)–(6) of [GraphCurvature](GraphCurvature.md) and the scalar Euler derivative give
\[
 L_F(p)=\langle P_F,Jp\rangle+\int Dp[X]\,d\mu,\qquad
 P_F=\iint F(x,y)\mathcal V(x)\mathcal V(y)\,dx\,dy ,
\]
\[
 X_q=\kappa\{A Z_q-C+\Gamma^j B_j\},\qquad
 X_\phi=\kappa\{A Z_\phi-\tfrac12(q^{-1}B)\cdot d\phi\}.                  \tag{2}
\]
Here \((\Gamma^j)_{ab}=\Gamma^j_{ab}(q)\), and \(\kappa Z\) is the complete variation for unit lapses. These formulas first hold on separated terms and extend by the same convergence. \(P_F\) is an ordinary \(L^2\) vector with \(\|P_F\|_2\le C_0\|F\|_{L^1}\), using the chart moments of \(\|\mathcal V\|_\infty\).

Every smooth symmetric tensor field \(T\) on the coordinate torus has a unique **translation score** \(S_T\) with
\[
 \langle S_T,Jp\rangle=\int Dp[(T,0)]\,d\mu .
\]
Use the chart lift of [GraphKinematics section 3](GraphKinematics.md), now with physical velocity \(T(x)\) independent of all field values. The same inverse fiber differential, cutoff inside the value chart, \(C^{34}\) bound and square summation of weighted chart speeds give the bounded functional and Riesz representation. The deformation is only needed for a chart-dependent short interval. This proof does not assume that arbitrary translations preserve the positive cone. Testing a linear metric average contracted with \(T\) gives \(\int |T|^2\), so the map \(T\mapsto S_T\) is injective.

Subtract \(P_F+S_{-\kappa C}\). The residual derivation in (2) gives precisely the product rule (2) of [GraphSkew](GraphSkew.md). If \(A\ne0\) somewhere, the second-derivative expansion (16) of [GraphCurvature](GraphCurvature.md) applies with lapses \(A,1\). The extra first-derivative term contributes \(O(n^{-5})\) on a ray by [GraphSkew (5)](GraphSkew.md), hence disappears at scale \(n^4\). The second-derivative tests force an unbounded residual. If \(A=0\) then the first-derivative expansion applies with \(W=B\). Its proof uses just the coefficient of \(\partial q\), and allows any smooth \(B\). The two-entry tests force \(B=0\). With both zero the residual is zero, proving (1) with \(Z_F=P_F+S_{-\kappa C}\).

[GraphSkewJets](GraphSkewJets.lean) checks this implication from the two sets of individual ray estimates for the same residual, its product rule, and its vanishing when the coefficients vanish. The smooth kernel expansion, translation score construction and identification of the chart data in (2) are analytic.

## Two checks on a regulator

1. **A split can erase the whole signal.** Multiply a smooth antisymmetric kernel by smooth even factors of \(y-x\) that vanish near zero and tend to one elsewhere. Now \(A=B=C=0\) and \(P_F=0\), so the result is zero exactly. Such kernels are dense in skew \(L^2\) by smoothing and cutting off. Any continuous Hilbert-valued prescription on that space agreeing with the separated rows must vanish on the entire skew sector.
2. **A symmetric split can leave a finite contact term.** Take
\[
 F_j(x,y)=\frac{1-\cos(j(y_1-x_1))}{j^2}.
\]
For \(j\ge1\), \(A=B=0,\ C=e_1\otimes e_1\). This is the combination of lapse pairs \((1,1),(\cos jx_1,\cos jx_1),(\sin jx_1,\sin jx_1)\) with weights \((1,-1,-1)/j^2\). The kernels tend to zero even in \(C^1\). Their vectors converge in norm to the nonzero score \(S_{-\kappa e_1\otimes e_1}\). Thus even on the representable smooth kernels the operator from \(L^2\) kernels to vectors is not closable.

## How much transverse smoothness suffices?

For translation-invariant kernels \(F(x,y)=f(y-x)\), boundedness in the \(H^s(\mathbb T^3)\) smearing norm holds exactly for \(s>7/2\), on smooth \(f\) with \(f(0)=0,\ df(0)=0\). This concerns the smearing norm of the vacuum row. Indeed \(P_F\) is bounded already in \(L^2\) smearing norm. The score is a fixed injective linear map on constant symmetric tensors. Its coefficient is proportional to the Hessian of \(f\) at zero. Cauchy–Schwarz bounds this Hessian when \(\sum_k |k|^4(1+|k|^2)^{-s}<\infty\), equivalently \(s>7/2\).

For sharpness let \(K_j=\{k\in\mathbb Z^3:2^j\le\|k\|_\infty<2^{j+1}\}\). Take
\[
 h_j(z)=\frac{\sum_{k\in K_j}(1-\cos(k\cdot z))}
                  {\sum_{k\in K_j}k_1^2}.
\]
Signed permutations give \(\partial^2 h_j(0)=I\). Counting cube shells gives \(|K_j|\asymp 2^{3j}\) and denominator \(\asymp 2^{5j}\). The constant coefficient is \(O(2^{-2j})\), and the squared \(H^{7/2}\) norm of the oscillating part is \(O(2^{3j+7j-10j})=O(1)\). These parts have disjoint Fourier supports. The average over \(1\le j\le r\) therefore tends to zero in \(H^{7/2}\), hence also in \(L^2\) and every weaker Sobolev norm. Its Hessian is still \(I\), so its output tends to \(S_{-\kappa I}\ne0\). This proves nonclosability through the endpoint. The counting argument is outside Lean.
