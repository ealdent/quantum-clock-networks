# Does subtraction restore a local time commutator?

**For the marked positive-metric law the answer depends exactly on the spatial shift.** With an active shift the two ordered terms lose their common leading singularity, yet their difference still has no Hilbert vector on the constant. Even a return probability detects this failure.

Use [the graph law](GraphKinematics.md), [the curvature potential and conventions](GraphCurvature.md) and the unit vector \(\psi=J1\). The matter field, when included, may have a polynomial self-interaction. For smooth real lapses \(N,M\), set
\[
 W=N\,dM-M\,dN,\qquad b=q^{-1},\qquad Y=bW,\qquad
 L(p)=\langle V_M,H_N Jp\rangle-\langle V_N,H_M Jp\rangle .
\]
The inner product is linear in the second slot. \(V_N=H_N\psi\), similarly for \(M\). Thus \(L\) tests the formal product difference on \(\psi\) against \(Jp\).

* There exists a vector \(z\) with \(L(p)=\langle z,Jp\rangle\) on all tests **if and only if** \(W\equiv0\). In this case \(L=0\).
* For \(W\not\equiv0\), take any self-adjoint extensions and the associated groups \(U(t)=e^{-itA_N}, V(s)=e^{-isA_M}\). Put \(a=U(t)V(s)\psi,\ c=V(s)U(t)\psi\). Along **every** approach to zero with \(ts\ne0\),
\[
 \frac{\|a-c\|}{|ts|}\longrightarrow\infty,\qquad
 P=1-|\langle a,c\rangle|^2\longrightarrow0,\qquad
 \frac{P}{t^2s^2}\longrightarrow\infty .                 \tag{1}
\]
Here \(P\) is the probability of missing \(\psi\) after the loop \(U(t)^*V(s)^*U(t)V(s)\). The limits are uniform over extensions. They concern kinematical normal evolutions. We do not assume these operations descend to a physical Hilbert space.

For \(N=1,\ M=\sin y_1\), the one-form \(\cos y_1\,dy_1\) activates (1). For \(N=M=1\), [each ordered product already fails](GraphCurvature.md) but the weak difference vanishes. Vanishing of the weak difference alone makes no assertion about the norm of the divided loop for arbitrary extensions.

## 1. What survives the cancellation

Use the two real approximations of [GraphCurvature section 1](GraphCurvature.md). Their potential products both tend to \(V_N V_M\). Call the difference of their variations \(d\). On any tests
\[
 L(p t)=\langle J\bar p,d(t)\rangle+\langle J\bar t,d(p)\rangle .
 \tag{2}
\]
In particular \(L(p)=\int d(p)\,d\mu\). All terms proportional to \(NM\) in (6) of that note cancel. By integration by parts in the scalar gradient term, the components of the variation applied to a test at fixed material map are
\[
 X_q=-\kappa(N\nabla^2M-M\nabla^2N)
     =-\tfrac{\kappa}2\,\mathcal L_Y q,\qquad
 X_\phi=-\tfrac{\kappa}2\,Y^i\partial_i\phi .
 \tag{3}
\]
Indeed \(qY=W\) and symmetrizing \(\nabla W\) cancels the product of first derivatives. This proves the zero-shift direction. In fixed coordinates the first-derivative part of \(X_q\) is \(\kappa\Gamma^j_{ab}W_j\). At a coordinate covector \(k\), replace the differentiated metric by \(k\otimes T\). The real coefficient apart from \(\kappa/2\) is
\[
 S_k(T,Y)=k\otimes(TY)+(TY)\otimes k-(k\cdot Y)T .       \tag{4}
\]
The direction \(Y\) depends on the metric. A spatial transformation of the whole sample including its recovered material labels is a different operation.

## 2. The first-derivative Fourier coefficient

Write \(u^p_n=\int e^{-in k\cdot y}q_p(y)\,dy\) with a matrix entry \(p\), a positive coordinate covector \(k\) and normalized physical volume \(dy\). Use the material chart, phase and marks of [GraphCurvature section 3](GraphCurvature.md), in particular \(Q(x)=q(gx)\), \(w=|\det Dg|\), \(\varphi=k\cdot g\), \(s=|D\varphi|^2\), \(e_n=e^{-in\varphi}\), \(z_i=e_1(p_i)\), \(y_i=g p_i\). With \(f_i=96\pi(2\pi)^{-3}c_iw(p_i)s(p_i)^{-3}\) and the marked metric tensors \(T_i\), the two expansions are
\[
 \begin{aligned}
 n^6u^p_n &=\sum_i a_{pi}z_i^n+o(1), &a_{pi}&= f_i(T_i)_p,\\
 n^5d(u^p_n)&=\sum_i b_{pi}z_i^n+o(1),&
 b_{pi}&=\tfrac{i\kappa}2 f_i S_k(T_i,Y(y_i))_p.          \tag{5}
 \end{aligned}
\]
For \(-n\) in the labels and positive \(n\) in the powers on the left, invert \(z_i\) and negate \(b_{pi}\). This sign is essential.

The value expansion is (11) there. For the variation write
\[
 F=w(X_q\circ g)_p=\sum_{\alpha,a} C^a_\alpha\partial_a Q_\alpha+E,
 \qquad \Delta^2 F=\sum_{\alpha,a} C^a_\alpha\partial_a U_\alpha+R,
 \qquad U_\alpha=\Delta^2 Q_\alpha .
\]
Here \(\Delta\) is the flat material Laplacian. The coefficients and \(E\) belong to \(C^{2,1}\cap W^{5,1}\) since (3) only uses undifferentiated field values in these factors. Thus \(F\in W^{4,1}\) and \(U_\alpha,R\in W^{1,1}\). To check the last remainder, after one more derivative every term with derivatives on both \(C\) and \(Q\) has total order at most six, individual orders at most five and at most one factor above order three. The factor of higher order is integrable, the others bounded. Mollification passes these products in \(L^1\) by convergence of the integrable factor and bounded almost everywhere convergence of its partners.

Apply \(n\Delta^2\) to \(s^{-2}e_n\). The lower powers of \(n\) up to four paired with \(F\) tend to zero by (10) there. Transfer \(\Delta^2\) to \(F\), use \(R\in W^{1,1}\) and integrate by parts once. With unnormalized material volume the result is
\[
 n^5\int F e_n\,d^3x
 = i n^2\sum_\alpha\int U_\alpha K_\alpha e_n\,d^3x+o(1),\qquad
 K_\alpha=s^{-2}\sum_a C^a_\alpha\partial_a\varphi .
\]
The term in which the last derivative missed the phase is \(o(1)\) since its amplitude belongs to \(W^{1,1}\). Equation (15) there transfers \(-n^2\int U_\alpha K_\alpha e_n\) to \(\int (K_\alpha/s)e_n\,d\Delta U_\alpha+o(1)\). The atomic part is \(-96\pi\sum_i c_i(T_i)_\alpha\delta_{p_i}\). The two signs cancel. Since \(Dg^{-\top}D\varphi=k\), (4) gives precisely the second line of (5), including the normalization. The bounds here use derivatives of \(g\) well within the original chart bounds. As in the value calculation, all remainders are bounded by polynomials in the chart constants. The supremum envelope \(B\) of the four scaled rays has every finite moment. For fixed \(p_0\in D\), \(|Jp_0|B^2\in L^2(\mu)\).

## 3. Two entries detect the shift

For a fixed integer offset \(m\ge0\), take \(t_n=n^{11}u^p_{-n}u^r_{n+m}\). Then \(\|J(p_0t_n)\|=O(n^{-1})\). The Leibniz rule and (5) give
\[
 \frac1j\sum_{n<j}d(t_n)\ \longrightarrow\
 Z=\sum_i (a_{pi}b_{ri}-b_{pi}a_{ri})z_i^m
 \quad\text{in }L^2(\mu).                                \tag{6}
\]
The ratios \(n/(n+m)\) tend to one, the series are absolutely summable, unequal phases disappear in the mean, and \(2B^2\) dominates the derivatives. The phases are pairwise distinct almost surely for each of the three rays.

Using the same entry twice kills the signal. If every \(Z\) vanished, taking the countable intersection and extracting each atom by Cesàro averaging in \(m\) would give zero for all two-entry minors of \(T_i,S_k(T_i,Y(y_i))\). The final term of (4) drops out. Write \(Z'=T_iY(y_i)\). If \(Z'_j\ne0\) choose another index \(l\ne j\). The tensors \(e_j\otimes Z'+Z'\otimes e_j\) and \(e_l\otimes Z'+Z'\otimes e_l\) are linearly independent by their \(jj,lj\) entries. They cannot both be proportional to \(T_i\ne0\). Thus \(T_iY(y_i)=0\) for every mark. The marks of each color are dense, the corresponding tensor field continuous, and the color tensors span the metric at every point by the invertible fiber differential. Hence \(qY=W=0\).

For an active shift some fixed \(k,p,r,m\) therefore have \(Z\ne0\) in \(L^2\). Density gives a fixed \(p_0\) with \(\int(Jp_0)Z\,d\mu\ne0\). Even metric cylinders suffice here because (3) on metric-only tests is a measurable function of \(q\). By (2), the averages of \(L(p_0t_n)\) have the same nonzero limit. A vector representing \(L\) would force these pairings to go to zero. Moreover the averages over \(j\le n<2j\) have that same limit, so each sufficiently large band contains a test with response bounded away from zero.

## 4. From a weak pairing to a loop probability

Put \(D=(a-c)/(ts)\). Move each outer difference quotient onto a fixed test as in [GraphCurvatureOrbit section 1](GraphCurvatureOrbit.md). Only first derivatives enter. This gives \(\langle D,Jp\rangle\to-L(p)\) uniformly over extensions. For any proposed bound \(R\), one fixed test with \(|L(p)|>R\|Jp\|\) implies \(\|D\|>R\) eventually. On the other hand \(\langle D,\psi\rangle\) has a finite limit, so
\[
 \frac{|\langle D,c\rangle|}{\|D\|}
 \le\frac{|\langle D,\psi\rangle|}{\|D\|}+\|c-\psi\|\longrightarrow0 .
\]
Both outputs tend to the unit vector \(\psi\). For unit \(a,c\) one has
\[
 \frac{P}{(ts)^2}=\|D\|^2-|\langle D,c\rangle|^2 .
\]
This proves (1) and \(P/\|a-c\|^2\to1\). In particular no choice of overall phase can restore a bounded divided difference.

There is a quantitative version. In the band above let \(w_j=J(p_0t_n)\) for the detected pair. The same weighted chart estimate as [GraphCurvatureOrbit (6)](GraphCurvatureOrbit.md) costs one extra power since the prefactor is \(n^{11}\). Thus
\[
 \|w_j\|\le C/j,\qquad \|H_Nw_j\|+\|H_Mw_j\|\le Cj^{39}.
\]
Write \(\delta=\max(|t|,|s|)\). Apply (5) there for both orders to bound the error in the divided pairing by \(C\delta^{1/20}j^{39}\). Choose \(j=\lfloor\epsilon\delta^{-1/780}\rfloor\) for a small fixed \(\epsilon>0\). The divided pairing stays bounded away from zero. Hence \(\|D\|\ge c_1\delta^{-1/780}\) and \(P\ge c_2 (ts)^2\delta^{-1/390}\) at small increments. These sufficient exponents need not be sharp.

## Proof boundary

[GraphSkew](GraphSkew.lean) is the Lean entry point. `Pair.criterion` uses the two first variations and the common multiplication limit, and `Pair.detect` proves the two probability limits. [GraphSkewTime](GraphSkewTime.lean) proves the norm result. [GraphSkewExperiment](GraphSkewExperiment.lean) permits varying extensions under convergence of the first derivatives. [GraphSkewChannel](GraphSkewChannel.lean) supplies the small test in each band. The construction of the law, Euler and chart calculus, verification of the individual Fourier expansions and bounds, group generation, extension uniformity and quantitative exponents are arguments on paper. See [two-point smearings](GraphSmearing.md) for the exact role of the diagonal.
