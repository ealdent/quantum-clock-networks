# A single normal generator already tests the support of the metric law

**Result.** Consider a representation by multiplication on smooth positive spatial metrics on the three-torus. Suppose a nonzero vector and all its first bounded readings below belong to the tested domain of a symmetric normal operator. If its quadratic kinetic term gives the ordinary ADM double commutator on the specified polynomial tests, its lapse must be identically zero. See [`single_normal` and `operator_no_go`](LapseOneNormal.lean).

The proof works at one fixed lapse, including a sign-changing lapse. It uses neither the bracket of two normal generators nor an operator representing a spatial motion. It does not require the law to have a density with respect to another law, to satisfy a field equation, to admit Gaussian coordinates, or to have moments of the metric or its derivatives. It applies off the constraint surface. In particular the vector need not be annihilated by the generator.

## What is tested

Use normalized coordinate measure on the flat *reference* torus and write \(M\) for spatial averaging. At a sample \(z\), set
\[
 v=\sqrt{\det q},\qquad a=(1+v)^{-1},\qquad
 A_p=M(p a),\qquad \gamma=v a^4 .
\]
The reference density in \(1+v\) is fixed in these coordinates. \(A_p\) is a kinematic probe. No claim of gauge invariance is made for it. Both \(a\) and \(\gamma\) lie in \((0,1]\). Samples can have arbitrary multiplicity and additional fields. Only the joint measurability of \(v\) in the sample and point is imposed in [`Cap.Ensemble`](LapseCapEnsemble.lean).

For the conventions of the local ADM algebra, [the Euler derivative](LapseCapInsertion.lean) is the volume covector with test \(-p a^2\). The formally checked [kinetic contraction](LapseCapSymbol.lean) is
\[
 -2 M\!\left(\delta A_p : {\cal A}_{q,L}\delta A_p\right)
   =\frac34 M(Lp^2\gamma).
\]
Here \({\cal A}_{q,L}\) is the quadratic kinetic map. This calculation supplies the right side that the quantum double commutator is **asked** to realize. An overall real factor \(\kappa\ne0\) accommodates the convention for the kinetic coefficient, including powers of \(\hbar\). Adding a multiplication potential does not change the test. Changing the principal symbol can change it.

The vector \(\psi\) belongs to a complex subspace \(D\) of the space of square-integrable Hilbert-valued functions. The operator \(H=H_L:D\to{\cal H}\) is complex linear. \(F_p\) acts as \(A_p\) by multiplication. For every real smooth spatial label \(p\), \(F_p\psi\in D\). The symmetry actually used for the spatial bound is
\[
 \operatorname{Re}\langle H F_p\psi,y\rangle
   =\operatorname{Re}\langle F_p\psi,H y\rangle,\qquad y\in D .
\]
The subspace can be nondense. No bound on the order of the operator or on high frequencies is included.

For a tested \(p\) with \(|p|\le1\), let \(X_j=F_p^j\psi\) and
\(d=(3\kappa/4)M(Lp^2\gamma)\|\psi(z)\|^2\). Use a real symmetric table \(h\) with
\[
 h_{0n}=\operatorname{Re}\langle H\psi,X_n\rangle,\qquad
 h_{1n}=\operatorname{Re}\langle HF_p\psi,X_n\rangle,\qquad
 h_{j+2,k}-2h_{j+1,k+1}+h_{j,k+2}=\int A_p^{j+k} d\,d\mu.
\]

The third equation is \([[H,F_p],F_p]\) between powers. For a common operator domain set \(h_{jk}=\operatorname{Re}\langle HX_j,X_k\rangle\). The weaker [`Form`](LapseOneOrbit.lean) requires just the table and \(X_j\in\overline D\). Higher rows need no representing Hilbert vectors. There is no \(H^2\) test. [`missing`](LapseOneMissing.lean) only calls on the table for two countable sequences chosen on one window. The first-row *domain* assumption still covers **all** smooth labels.

## Why the field cannot be smooth

1. **Symmetry limits how much the responses can grow.** Project \(H\) to \(\overline D\). The [projection](LapseOneCompression.lean) preserves both specified rows. The norm of the real linear map \(p\mapsto PHF_p\psi\) is lower semicontinuous in the uniform topology. Indeed its strict lower bounds are witnessed by testing against individual \(y\in D\), and symmetry moves \(H\) onto that fixed \(y\). The [Baire argument](LapseOneBaire.lean) bounds the map on a neighborhood specified by finitely many derivatives. Thus there is an integer \(m\) such that, on either sequence
   \[
   p_n=e\cos(n k\cdot x),\qquad q_n=e\sin(n k\cdot x),
   \]
   the norms of \(V_p=PHF_p\psi-F_pPH\psi\) grow at most as \(B(n+1)^m\). [The order](LapseOneOrder.lean) is chosen before \(k\) and \(e\). The constant may depend on both. Here \(k\in\mathbb Z^3\setminus\{0\}\), \(|e|\le1\), and \(e\) is smooth. See [the jet estimates](LapseOneRayJet.lean) and [the velocity estimate](LapseOneResponse.lean).

2. **The contact limits how much a reading can concentrate.** Telescoping the [table differences](LapseOneEntries.lean) and using symmetry gives, for every real polynomial \(G\),
   \[
   \int G'(A_p)d\,d\mu=-2\operatorname{Re}\langle V_p,G(F_p)\psi\rangle .
   \]
   For \(g_0(x)=x,\ g_{j+1}=g_j(1-g_j^2/3)\), take \(G=Tg_{T^2}\), \(T\) a positive integer. On \([-1,1]\), \(|G|\le2\) and \(G'/T\) is between \(\max(0,1-T^2x^2)\) and 1. [These inequalities](LapseOneClamp.lean) use only the recurrence. Choose a constant \(c\) with \(cd\ge0\). Then
   \[
   \int g_{T^2}'(A_p)\,c d\,d\mu
       \le 4|c|\,\|V_p\|\,\|\psi\|/T .
   \]
   This step uses [only polynomials](LapseOneProbe.lean), so no assumption about smooth functional calculus on the operator domain enters.

3. **The two quadratures have a fixed total contact.** At a point \(x_0\) where \(L\ne0\), take \(r=1/L(x_0)\) and a [smooth window](LapseOneWindow.lean) equal to 1 there and nonzero only where \(r L>0\). With \(c=r/(3\kappa/4)\) the two oriented densities are nonnegative. Their [sum](LapseOnePair.lean) at \(z\) is exactly
   \[
      r M(L e^2\gamma)\|\psi(z)\|^2 ,
   \]
   independent of \(n\).

4. **Pass to individual samples.** Put \(T=(n+1)^{m+2}\). Both bounds in step 2 are summable in \(n\). Thus for almost every sample with positive combined density, for **every sufficiently large** \(n\)
   \[
   \max(|A_{p_n}|,|A_{q_n}|)>\tfrac12(n+1)^{-m-2}.
   \]
   Otherwise both polynomial derivatives divided by \(T\) would be at least \(3/4\) along a subsequence, contrary to [almost sure summability](LapseOneTails.lean). [`Normal.floor`](LapseOneLaw.lean) proves this even when \(v\) is just jointly measurable and nonnegative. The exact support condition is that the state is nonzero at the sample and the window meets \(v>0\) in positive spatial measure. For fixed tests the exceptional set may depend on the tests.

5. **Compare with spatial regularity.** If \(ea\) has a smooth representative, [repeated spatial integration by parts](LapseOneParts.lean) gives faster decay than every inverse power for both coefficients. The derivatives can be arbitrarily large from sample to sample. Hence [the rough-law conclusion](LapseOneLaw.lean) is that smoothness of this windowed reading forces zero volume there, almost surely on the state. For [smooth positive metrics](LapseOneMetric.lean) the volume is positive throughout the window. This forces \(\psi=0\), a contradiction.

## Scope

A smooth **classical** solution and a measure on smooth **quantum configurations** are different assumptions. A sharp state in a classical limit may be approached by states with much rougher support. The theorem leaves that possibility open. Nor does this rule out reduction before quantization, a different position algebra, a different short-distance symbol, or a form prescription without representative first rows. It does not decide whether clocks are fundamental.

For comparison, Lang and Schander [construct a metric Hilbert space on a lattice](https://arxiv.org/abs/2305.09650). A fixed lattice has no infinite sequence of independent spatial wavenumbers as used here. Thiemann [discusses quadratic forms for the Hamiltonian constraint](https://arxiv.org/pdf/2606.28788#page=3), including the need to regulate products. This test never takes a product of two Hamiltonian forms, but it **does** require a position representation, the indicated rows and a definite contact. No assertion is made that either construction meets those hypotheses. The [test for a specific rough metric law](HorizontalGaugeKinetic.md) uses a different bounded insertion and a different mechanism.

## Related domain test without a polynomial orbit

[`collapse_or_gap`](LapseCapDichotomy.lean) takes another route. It uses only first readings at a state, a unit-lapse quadratic contact, the six coordinate sines and cosines as further lapses, and an adjacent-mode condition on the weak bracket. It applies to jointly measurable nonnegative volume without moment assumptions. It identifies specific sums that must fall outside the domain.

Use \(k\in\mathbb N^3\), \(h=1+\sum_i k_i\), and let \(f_k\) be either the sine or cosine mode. For an axis \(i\), test the bracket of \(1\) and \(N=\sin x_i\) or \(\cos x_i\) on the first readings of \(p\) at \(k+e_i\) and \(q\) at \(k\). Assume
\[
 \operatorname{Re}(\langle H_1 F_p\psi,H_N F_q\psi\rangle-
 \langle H_N F_p\psi,H_1 F_q\psi\rangle)
   =\operatorname{Re}\langle F_p\psi,B_N(q)\rangle .
\]

Require the tested symmetries and locality of [`Study`](LapseShellForm.lean), so \([H_N,F_p]\psi\) is additive in \(Np\) alone, with the same map for all seven lapses. [The position bound](LapseCapSmear.lean) pays for the square summability of the first readings and boundedness of the reverse products. Unless volume vanishes almost everywhere on state support, [one fixed choice](LapseBudgetSingular.lean) of \(N\) and quadrature satisfies, for **every** real \(A\),
\[
 \sum_{k\in\mathbb N^3}
   \left(\frac{\|B_N(f_k)\|^2}{h^{10}}-\frac{A}{h^3}\right)_+=\infty .
\]
In particular neither \(O(h^{7/2})\) growth nor square summability after multiplication by \(h^{-5}\) works. [The discrepancy version](LapseBudgetWard.lean) allows absolute errors up to \(C h^2+h^5 g_k\) in the bracket, with \(g\ge0\) summable. The estimate uses the positive shell contact and a weighted sum of adjacent energy differences. The lattice cost \(h^{-3}\) diverges in three dimensions, even though the first readings have finite total squared norm.

For that same choice, **every** closed real linear operator taking each \(F_{f_k}\psi\) to \(B_N(f_k)\) omits a vector of the form
\[
 \sum_k a_k h^{-7/2}F_{f_k}\psi,\qquad \sum_k |a_k|<\infty .
\]
The coefficients may depend on the extension. Otherwise the [closed graph theorem](LapseBudgetGraph.lean) applied to the synthesis map would bound all scaled images. [`Gap`](LapseBudgetGap.lean) is stated in the Hilbert space and does not require the original algebra to include nonsmooth tests.
