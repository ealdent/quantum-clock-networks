# One bounded metric insertion tests the ADM kinetic term

## Statement

Take the rough metric law and the affine and spatial representation in [MovingGauge](MovingGauge.md). Fix one index \(i\). The single bounded average
\[
       A=\int\frac{F}{1+F},\qquad F=q_{ii},\qquad v=\sqrt{\det q}
\]
has the following property. There is **no** nonzero vector \(\psi\) and Hilbert vector \(D\psi\) representing the weak action of \([H(1),A]\) against the bounded polynomial tests below, with the ADM double commutator. There is no assumption on moments of the random geometry, support of the state, prescribed momentum field, two-lapse relation, vacuum, energy, or spatial covariance of the proposed \(H\). The assertion holds also with additional random variables and for every position law absolutely continuous with respect to the proposed metric law. The scalar potential, cosmological constant and curvature potential drop out of this particular test.

Here \(H\) uses the normalization of the unrestricted ADM polynomial waves. For general nonzero kinetic scaling, including a nonzero factor of \(\hbar^2\), rescale the proposed vector. The weak hypothesis is necessary, for example, on a common invariant domain with symmetric \(H\), the bounded position multipliers below, and the specified double commutator. It suffices to have this rule at one vector. An alternative definition of a normal generator omitting that test or changing the kinetic principal symbol is outside the result. A generator on a smaller domain may escape this conclusion.

## 1. Exact classical and operator identities

Let \(V\) be the kinetic map on the momentum of \(A\) at lapse one. The spatial average is normalized, as in the ADM code. Then
\[
 Vq=\frac{q e_i e_i^\top q-Fq/2}{v(1+F)^2},
 \quad VF=\frac{F^2}{2v(1+F)^2},\quad Vv=-\frac{F}{4(1+F)^2}.
\]
The scalar velocity vanishes. Put
\[
 U=v(1/F+6-3F),\qquad B=v^2F,\qquad b=B/(1+B),\quad
 Y=v(1-F),\quad a=F/(1+F).
\]
Direct differentiation gives
\[
                  VU=-3/4,\quad VB=Vb=0,\quad VY=-a/4.                        \tag{1}
\]
For each \(\lambda=2^{-n},\ n\ge0\), use the following local labels and their rates
\[
\begin{array}{c|c}
  T=1/(1+U^2)     & \nu T\\
  P=U/(1+U^2)     & -3T/4+\nu P\\
  b               & 0\\
  G_\lambda=Y/(1+\lambda Y^2) &
         -\dfrac{a}{4}\dfrac{1-\lambda Y^2}{(1+\lambda Y^2)^2}
\end{array}
\qquad \nu=3P/2 .
\]
All entries on both sides are bounded for fixed \(\lambda\). The unbounded \(U\) and \(Y\) are intermediate scalar expressions only. Each positive reciprocal used here is the square of the existing inverse root. These expressions are valid local algebra labels on smooth positive metrics and have the same elementary formulas on the rough support.

Smear the left column with translates of normalized nonnegative smooth bumps supported within \(2^{-k}\) of the center on the torus. For example on the cover, take a unit-integral Euclidean bump supported in the unit ball, scale it to radius \(2^{-k}\) preserving its integral and translate. Periodize and multiply by \((2\pi)^3\) to match the normalized torus average. A test \(G\) is any real polynomial of finitely many such averages at a common smoothing scale, with \(VG\) given by ordinary differentiation using the corresponding right column. The exact polynomial wave rule is
\[
                 [[H(1),A],G]=-2\,M_{VG}.                                      \tag{2}
\]
Indeed the position potential commutes with all these tests. The kinetic double bracket on one averaged label is \(-2\) times the Euler pairing with the momentum of \(A\). This is exactly the average of its variation. The ordinary operator commutator is a derivation on products. No derivative of the inverse metric on a rough state needs to be defined by a distributional limiting procedure.

With the inner product conjugate-linear on the left, a skew action \(D=[H(1),A]\) gives
\[
  \operatorname{Re}\langle D\psi,G\psi\rangle=\int VG\,|\psi|^2\,d\mu .          \tag{3}
\]
Equivalently there would exist \(w,p\in L^1(\mu)\), \(p\ge0\) and nonzero, with \(\int Gw=\int (VG)p\). Take \(p=|\psi|^2,\ w=\operatorname{Re}(\overline{D\psi}\,\psi)\). The integral identity alone fails for every such pair. By continuity of the sample fields and boundedness of every fixed test and its rate, dominated convergence removes the bump smoothing first. All remaining point tests below follow as limits of the smooth smearings. No point evaluation is required as a primitive operator.

## 2. An invariant reading of a moving quantity

Fix a point and a direction \((x,u)\) at which equation (1) of [HorizontalGaugeTail](HorizontalGaugeTail.md) and the difference chain rules hold almost surely, with \(u\ne0\). Such choices have full Lebesgue measure by Fubini. All the fields on the right in what follows are evaluated at \(x\). Let \(P_i\) be the rank-one orthogonal projection onto \(R^\top e_i/\sqrt F\) in the notation of that note. The leading matrices for \(W_n v,W_n F\) are \(vI,2FP_i\) respectively. Write \(D=b(1-b)>0\). Those for \(W_n U,W_n b\) are
\[
 M=UI+kP_i,\qquad k=-2v(1/F+3F),\qquad L=2D(I+P_i).
\]
Here \(2U+k=12Y\). Hence
\[
 \|L\|_{\rm HS}^2=24D^2,\qquad
 2\langle M,L\rangle_{\rm HS}=8D(2U+k)=96DY .
\]
Write \(a_n'=W_n U,\ b_n'=W_n b\) and \(S_j\) for the first \(2^j\) mean squares. On putting \(c=C(Dh(x)u)>0\), the mixed difference of powers tends to \(32DYc\), and \(S_j(b')\to 8D^2c\). Therefore
\[
 Y_j=\frac{D\,[S_j(a'+b')-S_j(a')-S_j(b')]}
            {4(2^{-j}+S_j(b'))}\longrightarrow Y .                           \tag{4}
\]
Each \(Y_j\) is built from values of \(b\) and differences of \(U\). It is invariant under (1) **at every finite resolution**. The limiting value has nonzero rate. We do not differentiate (4) under the limit.

## 3. Why bounded polynomials alone suffice

The following construction eliminates \(U\) as a primitive operator. Call a scalar \(V_0\) representable if \(Q\) and \(V_0Q\) are bounded polynomials in the left column above, \(Q>0\), and both have the same bounded logarithmic rate, meaning
\[
 VQ=\xi Q,\qquad V(V_0Q)=\xi(V_0Q),\qquad |\xi|\le K .
\]
No division occurs in this definition and the numerator may vanish. The class contains constants and all \(b\) values. For \(U_y-U_x\) take \(Q=T_yT_x\), numerator \(P_yT_x-T_yP_x\) and \(\xi=\nu_y+\nu_x\). The two terms proportional to \(-3/4\) cancel. The class is closed under addition, subtraction, multiplication and division by a positive member. For division cross multiply the original two pairs, giving common rate the sum of their rates. Thus both \(Y_j\) and \(G_\lambda(Y_j)\) are representable, where \(G_\lambda(y)=y/(1+\lambda y^2)\).

For a bounded representable \(V_0\), rescale \(Q\) by a constant so \(0<Q\le1\). The polynomials
\[
 R_n=V_0[1-(1-Q)^{n+1}]=(V_0Q)\sum_{j=0}^n(1-Q)^j
\]
converge to \(V_0\), bounded by \(\|V_0\|_\infty\). Their rates are \(\xi V_0(n+1)Q(1-Q)^n\), bounded by \(K\|V_0\|_\infty\) since \((n+1)Q(1-Q)^n\le1-(1-Q)^{n+1}\). These rates tend to zero pointwise even when the infimum of \(Q\) is zero. Equation (3) and dominated convergence give \(\int V_0 w=0\).

Apply this to \(G_\lambda(Y_j)\), then take \(j\to\infty\) at fixed \(\lambda>0\). The bound \(1+1/\lambda\) suffices. Thus \(\int G_\lambda(Y)w=0\). The last row of the table and (3) now imply
\[
            0=\int -\frac{a}{4}\frac{1-\lambda Y^2}{(1+\lambda Y^2)^2}p\,d\mu .
\]
Let \(\lambda=2^{-n}\downarrow0\). The integrands are dominated by \(p/4\). The limit is strictly negative since \(a>0\) and \(p\) is nonnegative and nonzero. This contradiction uses genuine bounded polynomial multipliers at every stage. No uniform bound on the operator norm of a differentiated product in all directions is presumed. Only the particular kinetic derivative in (2) is taken.

## 4. Domain and verification

The precise form version uses any submodule \(\mathcal D\subset L^2(\mu)\), any symmetric \(H:\mathcal D\to L^2(\mu)\), and a bounded self-adjoint \(A\). It only requires a nonzero \(\psi\in\mathcal D\), \(A\psi\in\mathcal D\), and \(G\psi\in\mathcal D\) for each named polynomial test. The incompatible identity is
\[
 2\operatorname{Re}(\langle H\psi,A G\psi\rangle-\langle A\psi,H G\psi\rangle)
        =-2\int(VG)|\psi|^2\,d\mu .
\]
By symmetry this would give (3) with \(D\psi=H A\psi-A H\psi\). There are no products of two Hamiltonians, no graph closure or core assumptions, and no requirement that \(H\) map \(\mathcal D\) into itself. All the test multipliers at fixed resolution are bounded smooth functions of the metric on positive compact matrix ranges. At fixed smooth affine or spatial transport their differentiability in orbit parameters follows by moving the spatial variable in the integral onto the smearing functions and smooth coefficients. A domain permitting these multipliers and the displayed ADM form at even one vector is already too large.

In namespace `ADM.MovingGauge.Horizontal.Kinetic.Bounded`, the Lean checks include

* `meter_momentum`, the three rate lemmas and `point_value`, `point_rate`, `point_bounds` in [Meter](HorizontalGaugeMeter.lean), [Rates](HorizontalGaugeRates.lean) and [Letters](HorizontalGaugeLetters.lean). [Principal](HorizontalGaugePrincipal.lean) proves `Expr.double` on actual polynomial waves. [Bridge](HorizontalGaugeBridge.lean) proves `Realizes.waves` for the matching smoothing profiles.
* `Mixed.limit`, `Leading.read` in [Mixed](HorizontalGaugeMixed.lean) and [Position](HorizontalGaugePosition.lean), and the polynomial elimination of denominators in [Uniform](HorizontalGaugeUniform.lean), [Carrier](HorizontalGaugeCarrier.lean), [Ratios](HorizontalGaugeRatios.lean) and [Laws](HorizontalGaugeLaws.lean).
* `Experiment.no_polynomial`, `Experiment.no_vector`, `Experiment.no_form` in [Experiment](HorizontalGaugeExperiment.lean) and [Bilinear](HorizontalGaugeBilinear.lean), and `MetricLaw.no_lapse` in [Law](HorizontalGaugeLaw.lean). The latter requires only two positive continuous jointly measurable fields \(v,F\), their leading statistics at one stencil, and a [smoothing](HorizontalGaugeSmoothing.lean) by probability measures supported within \(2^{-k}\) of the centers.

The leading stochastic input for the proposed metric law is the analytic argument in [HorizontalGaugeTail](HorizontalGaugeTail.md). The torus bump construction above gives the analytic instance of `Realizes`. Neither construction of the full infinite-dimensional law nor the bump periodization is claimed formal here.

An earlier variant in the enclosing namespace uses the unbounded insertion \(\int F\). Its straightened variable \(U_0=v/F\) has rate \(-3/4\), and \(B=v^2 F\) is invariant. Their leading matrices are \(U_0(I-2P_i)\) and \(2B(I+P_i)\). Hence
\[
 \frac{S_j(W B)}{2^{-j}+S_j(W B)+8B^2 S_j(W U_0)}\longrightarrow\frac1{1+U_0^2}.
\]
See `Formula.response`, `Observations.no_vector`, `Observations.no_bounded`. The bounded insertion and bounded polynomial tests above dispense with support and moment conditions for the same obstruction.

## 5. Any one nonzero lapse, including a sign-changing lapse

Fix a smooth real lapse \(N\not\equiv0\). Choose an open ball whose closure is contained in \(\{N\ne0\}\) and a smooth real weight \(\eta\) equal to \(1/N\) there. One can multiply by a smooth cutoff supported inside \(\{N\ne0\}\) and extend by zero. Replace \(A\) by \(A_\eta=\int\eta F/(1+F)\). It has absolute bound \(\|\eta\|_\infty\). Its kinetic velocity at lapse \(N\) is exactly \(N\eta V\). Choose smearing profiles \(f\) with \(fN\eta=f\). For the four labels above each velocity is ultralocal, so (2) holds unchanged with \(H(N), A_\eta\). This computation is in [Patch](HorizontalGaugePatch.lean) and [Local](HorizontalGaugeLocal.lean).

All centers can be taken in a smaller concentric ball. Choose a good \((x,u)\) there with \(u\ne0\) sufficiently small that the entire stencil
\[
 \Sigma=\{x+i2^{-n}u : n\ge0,\quad i=0,\ldots,r+1\}
\]
lies in that smaller ball. These conditions hold on an open set of positive measure before imposing the conull condition. Choose the support radii of the normalized bumps below both \(2^{-k}\) and the remaining distance to the larger ball. In every formula replace centers outside \(\Sigma\) by \(x\). This preserves all the difference readings identically. [Stencil](HorizontalGaugeStencil.lean) formalizes this restriction and `Patch.no_stencil` excludes the polynomial form already there. [Lapse](HorizontalGaugeLapse.lean) proves `Patch.Localized.waves`, the corresponding actual wave identities. Its assumptions are the matching of the smearing kernels and \(fN\eta=f\) only for centers on \(\Sigma\). The open-patch and bump choice just given is analytic.

## 6. Individual primitive averages suffice

There are two alternative domain tests.

* At one nonzero vector use all the real polynomial multipliers at each fixed scale, as in section 4.
* On any nontrivial linear space \(D\) invariant under the individual smeared labels, use only those **countably many single averages**. It suffices that \(D+A_\eta D\) is contained in the domain of \(H\). Symmetry of \(H\) and the displayed form identity for each single average at every vector of \(D\) already give a contradiction. Neither density nor invariance of the Hamiltonian domain is required.

For the second statement, put \(Kx=H A_\eta x-A_\eta Hx\) on \(D\). It is skew there. Real polarization of (3) at \(x+y\) gives, for one multiplication \(G\),
\[
 \operatorname{Re}\big(\langle Kx,Gy\rangle+\langle Ky,Gx\rangle\big)
   = 2\int(VG)\operatorname{Re}(\bar x y)\,d\mu.
\]
Use this identity for \(G\) at \(x,Jx\) and for \(J\) at \(x,Gx\). The two terms involving \(KJx,KGx\) cancel by skew symmetry. This proves (3) for \(GJ\) with rate \((VG)J+G(VJ)\). Constants and sums then force all polynomial tests from individual ones. Only real parts have been used. In particular a cyclic span generated from one vector by these averages suffices.

[Polar](HorizontalGaugePolar.lean) proves `Primitive.Weak.polarize`. [Primitive](HorizontalGaugePrimitive.lean) proves the product step and `Primitive.no_slots` for arbitrary skew \(K\). [Orbit](HorizontalGaugeOrbit.lean) proves `Primitive.no_local` for the actual two-domain formulation. The output is a restriction on the proposed Hilbert-space Hamiltonian, independent of the value assigned to the purely multiplicative part, any mixing of the recovered density sectors, and any choice of the spatial generators.
