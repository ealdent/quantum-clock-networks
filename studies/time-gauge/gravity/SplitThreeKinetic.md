# The kinetic contribution to three ADM normals

Take the divided commutator \(L(X,Y)=(XY-YX)/i\), the vacuum \(\Omega\), and the negative trace momentum at Fourier frequency zero from [SplitRepeatTrace](SplitRepeatTrace.lean). Its adjoint action translates the raw grid metric by \(tI\). Let \(N=n+1\) and \(M=N^3\). For a site operator \(A_x\), write \(A_f=M^{-1}\sum_x f_x A_x\). Use divided coefficients, so the operator in degree \(r\) is the \(r\)th adjoint derivative divided by \(r!\).

The two largest coefficients of the kinetic density are \(K_8,K_7\). Set \(T=Q_{11}+Q_{22}\) using indices \(0,1,2\). For every finite grid and any real smooth periodic lapses \(f,g,h\), [SplitThree](SplitThree.lean) proves

\[
\begin{aligned}
\langle\Omega,L(K_{8,f},L(K_{7,g},T_h))\Omega\rangle
 &=6\sum_x f_xg_xh_x,\\
\langle\Omega,L(K_{7,f},L(K_{8,g},T_h))\Omega\rangle
 &=0,\\
\langle\Omega,L(T_f,L(K_{8,g},T_h))\Omega\rangle
 &=0.
\end{aligned}
\]

The first line is the double-contraction contribution. The theorem also gives \(L(K_{r,f},K_{r,g})=0\) for \(r=7,8\) and \(L(K_{8,f},K_{7,g})=L(K_{8,g},K_{7,f})\).

## Derivation

The metric \(X\) and momentum \(P\) here are the symmetric parts of the nine raw slots of each type. The kinetic symbol is \(\det(X)^2[\operatorname{tr}(PXPX)-\tfrac12(\operatorname{tr}(PX))^2]\). Write a colon for the sum of products of corresponding entries. Translating \(X\) by \(tI\) gives

\[
K_8=P:P-\tfrac12(\operatorname{tr}P)^2,\qquad
K_7=2(\operatorname{tr} X)K_8+2\operatorname{tr}(XP^2)
      -(\operatorname{tr}P)(X:P).
\]

[SplitThreeKinetic](SplitThreeKinetic.lean) extracts these coefficients from the literal determinant and lowered tensor expression. The proofs use a polynomial identity on all real configurations to identify the Wick operators. In particular, both determinant factors contribute to the first term of \(K_7\).

For \(R=\mathrm{diag}(0,1,1)\), [SplitThreeTrans](SplitThreeTrans.lean) gives the response to \(P\mapsto P+sR\). The two symbols are affine in \(s\). Their slopes are \(-2P_{00}\) and

\[
B=-6X_{00}P_{00}-5(X_{11}+X_{22})P_{00}
  +(X_{11}-X_{22})(P_{11}-P_{22})+4X_{12}P_{12}.
\]

The order of the bracket matters. With \(L(T_x,P_{ij}(y))=M\delta_{xy}R_{ij}\), [SplitThreeTurn](SplitThreeTurn.lean) proves

\[
L(K_8(x),T_y)=2M\delta_{xy}P_{00}(x),\qquad
L(K_7(x),T_y)=-M\delta_{xy}{:B(x):}.
\]

The colons around \(B\) mean Wick ordering. The first identity gives zero in the other two vacuum brackets since \(T\) commutes with \(P_{00}\) and the derivative of the cubic symbol vanishes at the zero configuration.

For a single Wick product, the projected momentum covariance is
\(M(\delta_{ik}\delta_{jl}+\delta_{il}\delta_{jk})/4\) at a common site. The vacuum of its commutator with \(K_8\) is

\[
\langle\Omega,L(K_8(x),{:X_{ij}P_{kl}:(y))\Omega\rangle
=-\frac{M^2}{2}\delta_{xy}
(\delta_{ik}\delta_{jl}+\delta_{il}\delta_{jk}-\delta_{ij}\delta_{kl}).
\]

[SplitThreeContraction](SplitThreeContraction.lean) computes both orientations in the symmetric projection. Its eight terms for \(B\) have tensor coefficient
\(-6+5+1+1+5+1+1+4=12\). This gives \(-6M^2\), then \(+6M^3\) after the inner commutator. Only coincident sites contribute. The three site averages cancel the \(M^3\) factor.

## Use in the full bracket

[SplitThreeJet](SplitThreeJet.lean) identifies the top three normal coefficients as \(K_{8,f}\), \(K_{7,f}+U_{7,f}\), and \(H_{6,f}\), and proves that the ninth vanishes. For the degree-22 coefficient only permutations of \((8,7,7)\) and \((8,8,6)\) can occur. For \(c(x)=\cos x_0\) with mesh \(d=2\pi/N\), the external curvature calculation supplies \(U_{7,1}=0\), \(U_{7,c}=-(\sin d/d)^2T_c\), and \(\sum_x c_x^2=M/2\) on the regulator sequence. Substituting into the first identity gives \(-3M(\sin d/d)^2\) for the \((8,7,7)\) contribution to \(L(H_c,L(H_1,H_c))\). The order-22 derivative multiplies this by \(22!\). The full result also requires the separate cancellation of the \((8,8,6)\) terms and the adjoint Leibniz identity.

## Independent finite check

The companion script `three_check.py` uses exact rational arithmetic and the Python standard library. It expands the symmetric raw slots of the kinetic expression, checks curvature through second order at each of the 25 possible relative offsets, and enumerates all four ordered products of the nested commutator using Wick pairings. With \(N=21\) the real mode \(\cos(7x_0)\) takes values \(1,-1/2,-1/2\), so the check needs no floating-point trigonometry. The output before multiplication by \(22!\) is \(-83349/(4d^2)\) for the kinetic contribution and zero for the two-curvature contribution. The script checks one finite harmonic. The Lean kinetic identities above hold for all lapses.
