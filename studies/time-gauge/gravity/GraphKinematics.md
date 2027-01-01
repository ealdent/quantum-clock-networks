# A scalar positive-metric law with spatial transport and ADM kinetic contact

## What works

On the spatial three-torus one can have all of the following at once.

* A probability law on positive definite metric fields, with full support in the positive `C²` topology. There is an optional scalar field. Samples are `C²,¹`, meaning Lipschitz second derivatives. The states are ordinary scalar `L²` functions of these observed fields.
* Quasi-invariance under all smooth spatial diffeomorphisms and all smooth pointwise changes of the field values that are diffeomorphisms on each fiber. Spatial changes act unitarily, with genuine generators on a dense domain.
* For every smooth real lapse, a densely defined real symmetric closable normal operator on a common algebra of averaged ultralocal position tests. It has the ADM kinetic double commutator **as a vector identity**, including the stated unbounded multiplier domains. The potential can contain the actual classical scalar curvature. Each normal operator admits a self-adjoint extension on this Hilbert space.
* Exact spatial covariance of the closed minimal graphs. The spatial-spatial and spatial-normal brackets hold weakly on a common dense domain using only first-order generator domains.

The two-normal bracket **fails**, already on ordinary local volume insertions for just two fixed lapses. No higher-derivative observables in the position algebra are needed to detect that failure. In particular the construction answers a kinematical existence question. It gives neither the full constraint algebra nor a physical state solving it.

The idea is to randomize changes of coordinates on the **graph** of a rough metric. A nonlinear pointwise change of the metric is then left composition in a much smoother ambient diffeomorphism chart. A separately randomized spatial map is recoverable from third-order singularities of the observed metric. Its square-root likelihood commutes with the vertical kinetic differentiation.

### Status of the proofs

[GraphKinematics.lean](GraphKinematics.lean) imports the formal arguments in `ADM.GraphKinematics`. Lean proves the implications from Gaussian chart estimates and scalar transport to operators, the pointwise kinetic coefficients, graph identities, self-adjoint extension, marker identification, Fourier and small-strip tests, and two independent obstructions. The Sobolev construction of the explicit atlas, substitution into those hypotheses, torus measure arguments and smooth geometric calculus below are mathematical proofs outside Lean. In particular no Lean definition of a random Sobolev diffeomorphism or of this particular probability law is presupposed.

## 1. An ambient probability law

Use \(2\pi\)-periodic coordinates, normalized spatial volume \(dx\), and fixed linear Euclidean coordinates on the six symmetric entries of \(\log q\). Include \(\phi\) as a seventh coordinate if desired. Let \(m=6\) or \(7\), respectively. The graph lives in \(\mathbb T^3\times\mathbb R^m\). The law uses two independent charts.

| map | torus dimension \(d\) | order \(s\) of displacement | Gaussian base \(E\) | Cameron–Martin space \(H\) |
|---|---:|---:|---:|---:|
| vertical \(G\), only the last \(m\) components move | \(3+m\) | 26 | \(H^{14}\) | \(H^{20}\) |
| spatial \(g\), all components move | 3 | 60 | \(H^{48}\) | \(H^{54}\) |

The vertical chart is on a torus in the value variables too. Use \(\iota(u)=2\arctan u\) componentwise as a temporary coordinate, taking values in \((-\pi,\pi)^m\). Only a compact inner cube is used. In either chart the real Fourier coordinates of the Gaussian in an orthonormal basis of \(E\) have standard deviations \(\langle k\rangle^{-6}\), with the usual cosine and sine convention for opposite frequencies. The inclusion \(j:H\to E\) has norm at most one and
\[
 J=\|j\|_{\mathrm{HS}}^2=\sum_k\langle k\rangle^{-12}<\infty
\]
including the finite component multiplicity. The Gaussian exists by summability of expected squared norms. It gives positive mass to every ball, by finite-dimensional positive density and the independent tails. Truncation in those coordinates gives `MovingGauge.Series`. When changing only the vertical chart the independent spatial coordinates can be left in the untouched tail. Thus `Series` also applies on the product base with \(j\) landing only in the vertical summand.

### Inverse-jet coordinates

Write \(G=\mathrm{id}+u\) for a small displacement in either chart. With \(P_6(G^{-1},G(x))\) the Taylor polynomial **without constant term** in the increment, use the coordinates
\[
 \mathcal J(G)(x)=\int u+
 \sum_{\alpha=1}^d 12!\,[t^{12}]\,
 P_6(G^{-1},G(x))\big(G(x+t e_\alpha)-G(x)\big).
 \tag{1}
\]
Use normalized means and local lifts. For vertical changes take just the vertical components. Inverse jets through order six are rational expressions in the jets of \(G\) at \(x\), using \((DG)^{-1}\). Products, differentiation and matrix inversion near the identity give an analytic map into \(E=H^{s-12}\). Its differential at the identity is mean plus \(\sum_\alpha\partial_\alpha^{12}\). The lower-order inverse jets have no linear contribution to the order-twelve coefficient since the increment at identity is linear in \(t\). The differential is an isomorphism by its Fourier symbol. Both orders \(s-12\) and \(s-6\) are above \(d/2+1\). The inverse function theorem gives a chart with uniformly bounded first derivative and inverse derivative on a sufficiently small ball. Shrink all balls below as necessary.

For a small left change \(T=\mathrm{id}+\tau\) preserving the specified type of map, put \(Z=\mathcal J(G)\). Then
\[
 \mathcal J(TG)= Z+jK_T(Z),\qquad
 \|K_T(Z)\|_{H}+\|D_Z K_T(Z)\|_{E\to H}
 \le C\|\tau\|_{C^{s+8}} .
 \tag{2}
\]
Here \(TG=T\circ G\). To see the gain, the order-six inverse polynomial at \(TG(x)\), applied to \(T(G(x)+z)-T(G(x))\), agrees with the inverse polynomial for \(G\) through degree six in \(z\). This follows by composing with the invertible first jet and using equality of the two inverse maps through that order. Thus every remaining degree-twelve term contains at least seven increments of \(G\), each using at most six derivatives. This is the cancellation in [DiffJet](DiffJet.md), `Inverts.axis_gain`. The outer jets use at most twelve derivatives of \(\tau\) composed with \(G\). The algebra \(H^{s-6}\) controls all the resulting products. Varying \(G\) costs at most one extra outer derivative. For example the varied order-twelve outer jet is \((D^{13}\tau)\circ G\,\delta G\), with \(s+7\) derivatives of \(\tau\) sufficient. Matrix inversions have uniformly bounded derivatives on the small ball. Each difference and its differential vanish identically for \(\tau=0\). These finite formulas give the stated bound, including the mean term. Composition in integer Sobolev spaces and the one-outer-derivative rule also follow from [İnci, Kappeler and Topalov, Theorem 1.2](https://arxiv.org/pdf/1107.0488#page=5). Only identity neighborhoods on compact tori occur in this step.

Choose a nonnegative Lipschitz Gaussian cutoff \(\chi\), positive on an inner ball, zero outside it and normalized by \(\int\chi^2\,d\gamma=1\). Leave a collar inside the coordinate ball. Multiplication of (2) by a smooth function of \(\|Z\|^2\), one through a collar of the inner ball and zero off the larger ball, gives a globally defined correction with the same bounds up to a constant. On a product base use a product of cutoffs. Formula (2) still holds if \(T\) depends differentiably on a chart parameter and the same small bounds hold for the parameter derivative of \(\tau\) in \(C^{s+8}\). In that case differentiate the outer terms in this additional parameter. The identity term of \(T\) remains fixed.

### The probability space and saturation

Choose distinct \(p_i\in\mathbb T^3\), colored by \(\sigma_i\in\{1,\dots,m\}\), so every color has dense tails. Use \(c_i=1/(i+1)!\) for \(i\ge0\), a smooth compactly supported radial cutoff \(\theta\) inside one small coordinate ball, identically one near zero, and form
\[
 h(x)=\sum_i c_i\,e_{\sigma_i}\,\theta(x-p_i)|x-p_i|^3 .
 \tag{3}
\]
The translates are periodic. Balls can overlap. The series converges in \(C^{2,1}\) and \(W^{5,1}\) since the fifth derivatives are locally \(O(|x|^{-2})\). Choose the vertical chart so \(G\) sends the graph of \(\iota(h)\) into a fixed compact inner cube even on the collar. Let \(\Phi_i(x,\cdot)\) be a countable dense family of smooth fiber diffeomorphisms of \(\mathbb R^m\), including inverses in the compact-open smooth topology. Let \(g_j\) be a countable smooth dense family of spatial diffeomorphisms, permitting all components. Countable dense sets exist by the countable compact exhaustions and separability of the finite derivative spaces on each compact set, applied also to inverses via the product topology.

Independently choose the vertical index \(i\), spatial index \(j\) and the two cutoff Gaussian variables. Write \(G\) for the resulting small vertical map, \(g=g_j\circ G_{\rm spatial}\), and
\[
 u_0(x)=\Phi_i\big(x,\iota^{-1}G_{\rm vert}(x,\iota(h(x)))\big),\qquad
 (q,\phi)=(g^{-1})^*(q_0,\phi_0).
 \tag{4}
\]
Here \(q_0=\exp(\operatorname{Sym}u_0)\) on the first six coordinates. Omit the scalar throughout in pure gravity. Positivity is pointwise strict. This construction has full support among positive \(C^2\) data. For a smooth desired log field \(f\) use \(\Phi(x,u)=f(x)+\epsilon u\) with \(\epsilon>0\) arbitrarily small, approximate by centers, and use the two Gaussian balls near zero and spatial centers near identity. Smooth log fields are dense by convolution.

For each index take \(C_i\ge 1\) bounding all needed center norms through order 80 on the fixed larger collar. Include inverse derivatives at images, Jacobians and reciprocal Jacobians, and \(\exp(C\sup|\Phi_i|)\) there for a fixed large \(C\). For spatial centers use the same convention on the whole torus. A bound on a small neighborhood of each compact image follows by continuity, and one may include the reciprocal collar size. Choose positive index probabilities proportional to
\(2^{-i}(1+C_i)^{-i}\), independently in the two lists. Every fixed power of these bounds is integrable. The weights include no dependence on the later lapse or test. All estimates below involving a given test may have their own fixed polynomial degree. In particular \(q^{\pm1},v^{\pm1},\phi\) have all finite moments of their \(C^2\) norms, \(v=\sqrt{\det q}\). We use the notation \(P_{ij}\) for an unspecified polynomial upper bound in the two lists of constants.

For any smooth material fiber transformation \(D\), approximate \(D\circ\Phi_i\) by \(\Phi_k\). The changes \(\Phi_k^{-1}D\Phi_i\) tend to identity in \(C^{34}\) on a compact neighborhood of all sampled graph values in that chart. In \(\iota\)-coordinates extend their small displacement by a cutoff in a slightly larger cube to the vertical torus. The resulting changes are diffeomorphisms since the \(C^1\) displacement is small. Apply (2) and its cutoff. Each correction \(I+jK\) pushes the ambient Gaussian to an absolutely continuous law by `MovingGauge.Series.ac`. For **each** source point with positive cutoff, all sufficiently late changes land in the target positive cutoff by continuity and convergence to identity. Countably many changes suffice, as formalized in `Gaussian.Bank.quasi`. The same argument on spatial centers gives quasi-invariance under every smooth spatial diffeomorphism. Apply inverse changes for equivalence.

An Eulerian smooth fiber change at fixed \(g\) becomes a material change by conjugating with \(g\) and its Jacobian in (4). This material change only needs \(C^{34}\) approximability on compact sets with inverse. It follows by smooth approximation of the \(H^{60}\) map \(g\) in \(C^{36}\) through diffeomorphisms. Thus conditional quasi-invariance applies and Fubini gives equivalence on the joint law. No uniform index choice as \(g\) varies is needed. Quasi-invariance here concerns globally invertible changes. The infinitesimal directions used below need no global completeness.


## 2. Why this is a scalar law, and exactly how rough

At physical location \(y=gx\) the observed field \(u=(\log q,\phi)\) in real coordinates has the form
\[
 u(gx)=\Psi(x,h(x)).
\]
The fiber derivative of \(\Psi\) is invertible. Indeed exponential and logarithm on positive matrices are smooth inverses, congruence by \(Dg(x)^{-1}\) is a diffeomorphism of the cone, and each intervening fiber map is a diffeomorphism. The sampled \(\Psi\) is at least \(C^{10}\) on a neighborhood of the relevant compact set. For one fixed unit coordinate vector \(e\) define
\[
 M(y)=\left\|\lim_{t\to0}
 \frac{u(y+2te)-4u(y+te)+6u(y)-4u(y-te)+u(y-2te)}{8|t|^3}\right\| .
\]
Each summand in (3) away from its own center admits a cubic Peano expansion at a given point. The normalized remainder after its quadratic terms is bounded by a constant times \(c_i\), uniformly for the small increments. Thus summing the expansions through cubic order at that point is legitimate by domination, including when it is an accumulation point of centers. Only a center at the point itself has an even order-three remainder. Composition gives
\[
 M(gp_i)=c_i\,|Dg^{-1}(gp_i)e|^3
       \|D_u\Psi(p_i,h(p_i))e_{\sigma_i}\|,\qquad M(y)=0
       \text{ off the marks}.
\]
The ratio to \(c_i\) lies between \(C^{-1}\) and \(C\) for a sample-dependent finite \(C\), uniformly in \(i\). If two realizations have the same observed field, comparing amplitudes at corresponding marks forces equality of every sufficiently late label, because \(c_i/c_{i+1}=i+2\). Density then identifies the whole continuous map \(g\). These steps are `Marker.agree_tail` and `Marker.recover`.

Recovery is measurable. Take a countable family of compact subsets carrying full measure in the separable Hilbert charts, including the discrete centers. Existence follows, for example, by placing successively tighter bounds on the Gaussian Hilbert tails and taking a union as the probability losses decrease to zero. On each compact the observation into \(C^2\) is continuous, and so is \(g\) into \(C^{36}\). The images of closed preimages in the compact are compact. Uniqueness just proved gives a Borel function of the observed field, extended arbitrarily off the countable union of compact images. This factor argument is `Marker.factor`. The material field now follows by pullback. Hence \(L^2\) of the observed law is exactly \(L^2\) of the independent pair \((g,(q_0,\phi_0))\), **without** adjoining the unobserved ambient Gaussian coordinates or center labels.

### Fourier stress test

For any smooth real local profile \(F(y,u)\) with \(D_u F\) nonzero somewhere along a sampled graph, the same fourth differences in **every** nonzero direction detect at least one mark. This follows by continuity of \(D_u F\,D_u\Psi\) and dense tails of each color. The assertion is about regularity of the spatial field, not a claim that every line intersects a mark. There is also a stronger statement concerning integrated Fourier coefficients on a ray.

Fix \(k\in\mathbb Z^3\setminus\{0\}\), \(\varphi(x)=k\cdot g(x)\) modulo \(2\pi\) and \(f(x)=|\det Dg(x)|F(gx,u(gx))\). In unnormalized Lebesgue coordinates,
\[
 \Delta^3 f=\sum_i b_i\,\delta_{p_i}+R,\qquad R\in L^1,
\quad b_i=-96\pi c_i|\det Dg(p_i)|\,
 D_uF(gp_i,u(gp_i))\,D_u\Psi(p_i,h(p_i))e_{\sigma_i}.
\]
In three dimensions \(\Delta |x|^3=12|x|\), \(\Delta^2 |x|^3=24/|x|\) and \(\Delta(1/|x|)=-4\pi\delta_0\) by flux through small spheres. The cutoff contributes an \(L^1\) remainder. In the composed field, terms other than the linear sixth derivative have at most one differentiated factor of order four or five. All lower derivatives through order three are bounded. For a rigorous chain rule mollify (3). The linear term uses a uniformly convergent coefficient against a mollified finite measure. For the other terms the single high derivative converges in \(L^1\), and lower derivatives are uniformly bounded and converge almost everywhere. Hence the formula holds distributionally. The \(b_i\) are absolutely summable with at least one nonzero by the color argument.

Test the identity against \(|D\varphi|^{-6}e^{-in\varphi}\). Its principal sixth derivative is \(-n^6 e^{-in\varphi}\). Every lower term is \(n^j\) times a smooth-enough coefficient times the same phase, \(0\le j\le5\). To integrate such a term against \(f\), integrate by parts \(j\) times with \(D\varphi/|D\varphi|^2\). The final amplitude lies in \(L^1\) since \(f\in W^{5,1}\) and \(g\) has more than the required derivatives. The remaining integral tends to zero by changing variables to \(gx\) and approximating \(L^1\) amplitudes by trigonometric polynomials. The same applies directly to \(R\). Thus for normalized Fourier coefficients,
\[
 n^6\widehat F(nk)=\sum_i a_i z_i^n+o(1),\qquad
 a_i=-(2\pi)^{-3}|D\varphi(p_i)|^{-6}b_i,\quad
 z_i=e^{-i\varphi(p_i)}.
 \tag{5}
\]
Almost surely the phases are pairwise distinct, simultaneously for all these lattice directions. For each pair, localize its two images to two disjoint smaller balls from a countable basis. Choose a smooth spatial vector field constant in the \(k\) direction near the first closed ball and zero near the second. For a short common interval the translates of the localized collision event are disjoint because the phase difference shifts by \(|k|^2t\) modulo \(2\pi\). Positive probability of the event would imply uncountably many disjoint events of positive probability by equivalence of translated measures. This proves the claim. The event of distinct phases depends only on \(g\).

Demodulating (5) by \(\overline{z_j}^n\) and averaging extracts \(a_j\). For \(a_j\ne0\) the Cesàro mean square is eventually at least \(|a_j|^2/4\). Lean verifies these consequences in `Marker.extract`, `Marker.power` and `Marker.no_rapid`. In particular \(1/(1+v)\) fails rapid decay on every fixed lattice ray. Section 4 gives a second, independent check using the kinetic contact itself. No analyticity or smooth-sample assumption is used.

## 3. Position algebra, Hamiltonian and multiplier domains

Temporarily use formal pairs \((g,(q,\phi))\) with independent arguments and arbitrary positive \(C^2\) fields. This lets us differentiate in the field at fixed \(g\) before passing to almost-everywhere equivalence. On observed samples use the recovered \(g\). Let \(D\) be the complex unital star algebra generated by the following real tests.

1. Smooth functions of finitely many real averages \(A_f=\int f(x,q(x),\phi(x))\,dx\). The local profiles and all their derivatives have polynomial growth in \(q,q^{-1},\phi\), and the outer functions and all derivatives have polynomial growth in their finite-dimensional arguments. The polynomial bounds can depend on the order. This includes individual averages, polynomial words and smooth bounded cylinder tests.
2. Every bounded real Borel function of \(g\). These are used for exact finite covariance. A smaller algebra suffices for the ordinary positions.

Take honest functions on the larger argument set so identities have well-defined derivatives by all smooth variations. Write \(J a\) for restriction to the observed law \(\mu\). This is a dense map into scalar \(L^2(\mu)\), without any assumption of injectivity. Indeed bounded averages of bounded smooth coordinates against trigonometric polynomials determine the continuous field. For example use bounded smooth strictly increasing transforms of each component. Their countable family generates the Borel field sigma algebra by recovering point values via convolution, then derivatives by difference quotients. Together with bounded functions of \(g\) these generate the pair sigma algebra. The bounded subalgebra is dense by monotone class in \(L^2\) for every finite measure absolutely continuous with respect to \(\mu\). All \(D\) moments are finite. Taking \((1+|p|^2)^2\mu\) gives `Positions.Total` for each \(p\in D\), since division of any \(L^2(\mu)\) function by \(1+|p|^2\) is an isometry onto that weighted space.

Use the symmetric tensor gradient \(P_a\) with ordinary contraction summing both off-diagonal entries and the scalar derivative \(\rho_a\), normalized against \(dx\). Write \(\partial a=(P_a,\rho_a)\). Fix any \(\kappa\in\mathbb R\setminus\{0\}\). Set
\[
 \mathcal A_q(N)(P,\rho)=\frac N v
 \left(qPq-\tfrac12(q:P)q,\;\rho/2\right),\qquad
 \Gamma_N(a,b)=\kappa\int \partial b:\mathcal A_q(N)\partial a\,dx.
 \tag{6}
\]
All products are bilinear, with complex conjugation inserted separately in inner products. For pure gravity omit the scalar slot. Each gradient is a finite sum of smooth profile gradients times cylinder coefficients and bounded factors of \(g\). Hence \(\Gamma_N\) is a symmetric real biderivation taking values in \(D\). `Fibre.freeze` supplies `ADM.Metric` at a point for the actual `Symbol.A`. Its auxiliary chart with zero derivatives only evaluates the pointwise kinetic tensor. No curvature is computed using that frozen chart. For \(F_p=\int p v\), `Fibre.volume`, `Fibre.contact` and `Kinetic.diagonal` verify
\[
 \mathcal A_q(N)\partial F_p=(-Np\,q/4,0),\qquad
 \Gamma_N(F_p,F_l)=-(3\kappa/8)F_{Npl}.
\]
This is the indefinite DeWitt sign. The target is the divergence-form ordering
\[
 \langle H_N J a,J b\rangle
 =\int\Gamma_N(\bar a,b)\,d\mu+\langle V_N J a,J b\rangle .
 \tag{7}
\]
For example \(V_N\) can multiply by \(\int N v(2\Lambda-R(q))\,dx\), with optional classical scalar gradient and polynomial potential terms. Only reality and integrability against \(D\) are needed for existence. Spatial covariance below uses the density transformation law. The \(C^2\) sample bounds give \(V_N J a\in L^2\) for each \(a\), even though \(V_N\) need not belong to \(D\).

### The crucial chart lift

For a real generator \(a\) in item 1 first consider an individual \(A_f\). In physical value coordinates the velocity is \(X=\kappa\mathcal A_q(N)\partial f\). At fixed spatial map \(g\), convert this to a vertical vector field on the value torus. At material point \(x\), the map \(u\mapsto(q(gx),\phi(gx))\) from the vertical chart variable \(u\) after the small \(G\) is
\[
 u\mapsto\Phi_i(x,\iota^{-1}u)\mapsto
 (Dg(x)^{-\top}q_0 Dg(x)^{-1},\phi_0).
\]
Apply the inverse of its **fiber differential** to \(X(gx,\cdot)\) evaluated at this image. Multiply the resulting field by a fixed smooth cutoff in the compact inner cube, one on every sampled value through the chart collar. This construction takes place before restricting to the rough graph. In particular no spatial derivatives of \(h\) occur. For a smooth cylinder take the linear combination of these fields with coefficients the derivatives of the outer function at the measured averages. For a generator \(w(g)\) take zero.

The resulting vertical field \(X_Z\), including its first chart-parameter differential, is bounded in \(C^{34}\) by \(P_{ij}\|N\|_{C^{34}}\) for fixed \(a\). To verify this count, the material conversion uses only \(g,Dg,\Phi_i\) and value-coordinate maps. Matrix exponential derivatives are bounded by constants times \(\exp(\|\log q\|)\) via the differentiated exponential series. Derivatives of matrix log are bounded polynomially in \(\|q^{-1}\|\) at positive orders by differentiating the resolvent integral for log, obtained by diagonalization from the scalar formula. Inverse fiber differentials obey the same type of bound. Spatial \(g\) and its first chart variation are uniformly controlled in \(C^{36}\) by \(H^{60}\). Cylinder coefficients differentiate under the material integral after changing variables \(y=gx\), including the smooth Jacobian \(|\det Dg|\). This only evaluates the vertical chart and its first variation at the fixed graph, a bounded evaluation by Sobolev embedding. All constants have polynomial growth in \(C_i,C_j\) by construction. For a Fourier profile \(f=\cos(k\cdot x)F(q,\phi)\) or the sine version the bound acquires at most \(\langle k\rangle^{34}\).

For small real \(\tau\) left-compose \(G\) by \(\mathrm{id}+\tau X_Z\) with the parameter frozen at the input. Use (2) with the chart cutoff. This is a global \(I+jK_\tau\) with \(\|K_\tau\|+\|D K_\tau\|\le P_{ij}\|N\|_{C^{34}}|\tau|\) in the indicated norms, changing only vertical coordinates. It is a genuine small correction for each pair of indices. There is no need for a common time of existence over all charts. On the positive cutoff every tested value \(b\) has ordinary derivative \(\Gamma_N(a,b)\), and a uniform difference quotient bound there for each \(b\) by compact value ranges and the mean value inequality. A merely Borel factor of \(g\) stays fixed. To give the chart bounded observables on all Gaussian inputs, use the actual configurations on the larger collar and evaluate at a single fixed pair outside. This preserves products, stars and all needed derivatives. These are precisely the inputs of `Gaussian.Lift`.

### From first-order transport to operators

Include the square roots of the index probabilities in the product cutoffs \(\chi_{ij}\). For a global change \(T=I+jK\) as above with \(\|K\|,\|DK\|\le B\), \(B^2,B^2 J\le1/2\), use
\[
 y=(\chi_{ij}\circ T^{-1})\sqrt{dT_*\gamma/d\gamma},\qquad
 \|y-\chi_{ij}\|_2\le\sqrt{10+8J}\,X_{ij}B .
 \tag{8}
\]
Here \(X_{ij}\) bounds both the sup norm and Lipschitz constant of the weighted cutoff. `Gaussian.weighted` proves this with the likelihood estimate of [MovingGauge](MovingGauge.md). The vector \(y\) gives exactly the transported averages. It need not have a strong derivative. The perturbed **cutoff** law need not be equivalent to the original cutoff law.

Let \(\lambda_{ij}\) be the resulting subprobability on observations and \(R_{ij}\) the speed from (8) for \(B=C_{ij}|\tau|\). Ordinary differentiation of the averages and Cauchy–Schwarz give
\[
 |\lambda_{ij}(\Gamma_N(a,b))|\le2R_{ij}\|b\|_{L^2(\lambda_{ij})}.
\]
Apply to \(wb\) and use Leibniz. The weighted constant becomes \(2R_{ij}\|w\|_{\infty,ij}+\|\Gamma_N(a,w)\|_{L^2(\lambda_{ij})}\), with supremum on the extended chart. Each constant is at most the square root of the mixture weight times a polynomial in the center bounds. Cauchy–Schwarz over the charts gives
\[
 \left|\int w\Gamma_N(a,b)\,d\mu\right|\le C_{N,a,w}\|J b\|_2 .
 \tag{9}
\]
This applies to every \(a,w\in D\) by algebraic generation. It proves continuity in the lapse in \(C^{34}\), and a bound by \(C\langle k\rangle^{34}\) for the Fourier profiles above at fixed lapse and weight. No differentiated disintegration formula has been used.

Lean derives (8) to (9) in `Gaussian.Lift.speed`, `Chart.Speed.weighted` and `Gaussian.Atlas.score`. Riesz representation and Hermitian symmetry then yield a unique operator on \(J D\) satisfying (7). A null test in the first input vanishes in all matrix elements by symmetry and (9). The operator is closable, real, linear in \(N\) on \(J D\), and \(H_N J1=V_N J1\). For all \(p,a\in D\) the product \(p H_N J a\) exists in \(L^2\). Indeed the test functional against \(\bar p b\) is bounded by (9), Leibniz and the potential domain. `Positions.graph` and `Positions.pointwise` use totality to identify the represented vector with the genuine product. Thus for \(p,r,a\in D\),
\[
 H_N J(pra)-pH_N J(ra)-rH_N J(pa)+prH_N J a
 =-2 J\big(\Gamma_N(p,r)a\big).
 \tag{10}
\]
See `Charted.develops`, `closable`, `positions` and `double`. The sign of (7) can be reversed in the kinetic term by changing \(\kappa\). With \(\kappa=\hbar^2\) the volume double contact in (10) is \(+3\hbar^2 F_{Npr}/4\).


## 4. Single-lapse check and roughness threshold

The law gives a quantitative check against any claim based on superpolynomial decay of all Fourier coefficients. Let \(n\in\mathbb Z^3\setminus\{0\}\), \(p_n(x)=\cos(n\cdot x)\) or \(\sin(n\cdot x)\), and \(A_n=\int p_n/(1+v)\). From (6),
\[
 -\operatorname{sgn}(\kappa)\,\Gamma_1(A_n,A_n)
  =\frac{3|\kappa|}{8}\int p_n^2\frac{v}{(1+v)^4}\,dx
  \ \ge\ \frac{3|\kappa|}{16}\min_x\frac{v}{(1+v)^4}.
\]
The minimum is positive sample by sample. No moment of its reciprocal is needed. For any fixed sequence of centers \(d_n\in\mathbb R\) and widths \(\delta_n>0\) test (7) with
\[
 b_n=-\operatorname{sgn}(\kappa)\,\delta_n
       \arctan((A_n-d_n)/\delta_n).
\]
These are in the smooth cylinder algebra. Their mixed contacts are nonnegative everywhere and at least half the displayed lower bound on \(|A_n-d_n|\le\delta_n\). By (9),
\[
 \|H_1 J A_n - V_1 J A_n\|\le C\langle n\rangle^{34},\qquad
 \int\Gamma_1(A_n,b_n)\,d\mu\le (\pi/2)C\langle n\rangle^{34}\delta_n .
\]
Consequently \(|A_n-d_n|>\delta_n\) eventually almost surely whenever \(\sum_n \langle n\rangle^{34}\delta_n<\infty\). Lean's `Positions.contact_bound` and `Positions.strip` use the actual kinetic vector norm and any sequence of signed step tests with this lower bound. At zero centers take \(\delta_n=\langle n\rangle^{-38}\) simultaneously on the three-dimensional lattice, for each real quadrature. The exponent is a sufficient one, with no assertion of optimality. This addresses the uniform-in-mode small-ball issue left open by a Cesàro lower bound alone.

The two verifications agree. A smooth observable depending just on the recovered \(g\) could have rapid spatial decay, but every \(\Gamma_N\) kills it. A nontrivial smooth local function of field values has the irregularity in (5) whenever its fiber differential is nonzero along the graph. The physical dimension three matters both for the cusp measure identity and for the ambient chart choice \(3+m<12\). The operator argument itself only uses summability of the stated chart costs.

## 5. Spatial covariance and first-order domains

For a smooth spatial diffeomorphism \(h\) use \(T_h(g,q_0)=(hg,q_0)\) in material variables. On observed metrics this is the tensor action \((h^{-1})^*\). Write \(\alpha_h a=a\circ T_h^{-1}\), and let \(\nu\) denote the law of \(g\). Then
\[
 k_h=\sqrt{\frac{d(h_*\nu)}{d\nu}},\qquad U_h a=k_h\,\alpha_h a .
\]
These unitaries obey the group law by change of variables. In observed coordinates \(\alpha_h\) takes \(D\) into \(D\), since the local profiles transform by an ordinary spatial substitution, congruence and its density factor. If \(N'=N\circ h^{-1}\) then
\[
 \Gamma_{N'}(\alpha_h a,\alpha_h b)=\alpha_h\Gamma_N(a,b),
 \qquad V_{N'}=\alpha_h V_N.
\]
For example under \(y=hx\), \(J_h=|\det Dh|\), the metric becomes \(Dh^{-\top}q Dh^{-1}\), the volume \(v/J_h\), and the two gradients \(Dh\,P\,Dh^\top/J_h,\rho/J_h\). In (6) the one remaining \(1/J_h\) cancels the volume of the coordinate change. The curvature density is natural under this smooth substitution.

The square root \(k_h\) need not be bounded. Let \(I_n=1_{\{1/n\le k_h\le n\}}\) for \(n\ge1\), \(w_n=I_n k_h\), \(r_n=(I_n/k_h)\circ T_h\), using zero off the truncation. These are bounded functions of \(g\) alone. Thus they belong to \(D\) and have zero kinetic derivative. They obey
\(\int w_n\alpha_h a\,d\mu=\int r_n a\,d\mu\). The cut operators \(I_n U_h\) converge strongly to \(U_h\). Testing (7) on this exact pair of truncations gives
\[
 H_{N'}J(w_n\alpha_h a)=I_n U_h H_N J a.
\]
Pass to the graph closure and apply the inverse change for equality. Lean's `Positions.Transport.exact_cut` and `Positions.covariance` give
\[
 U_h\,\overline H_N\,U_h^{-1}=\overline H_{N\circ h^{-1}}.
 \tag{11}
\]
This statement uses closed minimal graphs. It does not require \(U_h JD=JD\).

### Strong continuity and weak brackets

Let \(D_{\rm reg}\subset D\) retain every ordinary cylinder in item 1 but only smooth bounded cylindrical factors of \(g\) in item 2, for example smooth functions of finitely many point values of \(g\) on the torus. This is dense already by the ordinary bounded positions. For \(a\in D_{\rm reg}\) and \(h\) near identity,
\[
 \|U_h Ja-Ja\|\le C_a\|h-\mathrm{id}\|_{C^{68}} .
 \tag{12}
\]
Here is the estimate including the countable mixture and unbounded positions. Write \(\epsilon=\|h-\mathrm{id}\|_{C^{68}}\). In spatial chart \(j\) the translating change is \(g_j^{-1}h g_j\). Its norm difference from identity is bounded by \(P_j\epsilon\) in \(C^{68}\) by finite differentiation, with \(P_j\ge1\). For \(P_j\epsilon\) below a fixed threshold, (2) and (8) bound the squared Hellinger distance between the chart and its translate by \(C P_j^2\epsilon^2\), for the normalized chart. Otherwise the trivial squared distance at most four satisfies the same bound after increasing \(C\). The Hellinger distance of pushforwards decreases also with a nonnegative observation weight. Indeed relative to the sum of the measures, condition on the observation and apply Cauchy–Schwarz to the two square roots. Multiplying that inequality by the observed weight and integrating proves the weighted assertion. This applies first to each chart, then to forgetting the index. With observation weight \(|a|^2\), the sup on both chart images is polynomially bounded for \(h\) in this neighborhood. The squared norms sum with the index probabilities, giving \(\|(k_h-1)Ja\|\le C_a\epsilon\). Finally \(\|k_h(\alpha_h a-a)\|=\|a-a\circ T_h\|\le C'_a\epsilon\) by ordinary substitution and the uniform sample moment bounds. This proves (12). By density and unitarity it gives strong continuity. No continuity of the recovered \(g\) as a function of \(q\) was used.

Along a smooth one-parameter spatial flow \(h_t\) with vector field \(X\), (12) implies existence of the strong derivative \(L_X Ja\) at zero for \(a\in D_{\rm reg}\). The implication uses the unitary group law, as proved in `ADM.MovingGauge.in_domain`. With \(D_X=-iL_X\) the generator is self-adjoint on its Stone domain and acts on positions by the weak Leibniz rule with multiplier \(-i\,\frac d{dt}|_0\alpha_{h_t}a\). For unbounded \(a\) on the regular algebra this also follows by applying the finite identity to products and passing to pointwise almost-everywhere subsequences of the convergent \(L^2\) difference quotients. Thus the multiplier applied to the generator output exists there.

Equation (11) and the norm continuity of \(N\mapsto H_N J b\) in \(C^{34}\) give
\[
 \langle L_X Ja,H_N Jb\rangle+\langle H_N Ja,L_X Jb\rangle
   =\langle Ja,H_{X\cdot\nabla N}Jb\rangle .
\]
See `Positions.infinitesimal`. In the self-adjoint convention this is the weak bracket \([D_X,H_N]=iH_{X\cdot\nabla N}\). No spatial derivative of a normal output is taken. For a second smooth flow \(\ell_t\) of \(Y\), Taylor expansion of the four maps gives
\[
 h_t^{-1}\ell_t^{-1}h_t\ell_t
  =\mathrm{id}-t^2[X,Y]+O(t^3)
\]
in \(C^{68}\), where \([X,Y]=DY\,X-DX\,Y\). The linear and pure second derivatives cancel in pairs, leaving \(DX\,Y-DY\,X\). Use (12) on the relative change to the flow of \(-[X,Y]\) at time \(t^2\). Its action on a regular test differs by \(O(|t|^3)\). The rescaled group commutator therefore converges strongly on that test to \(-L_{[X,Y]}\). Lean's `orbit` takes the two first derivatives on each of the two test vectors and just this group commutator limit on the second. It gives \([D_X,D_Y]=iD_{[X,Y]}\) weakly. The same comparison of the time-\(t\) product with the flow of \(X+Y\), to error \(O(t^2)\), gives real linearity of \(L_X\) there.

### Self-adjoint extensions

Lean's `Charted.self_adjoint` proves the existence of self-adjoint extensions for all the lapses, including the potential and without a lower-bound hypothesis. Briefly, complex conjugation \(J_0\) fixes the real tests and their normal outputs. For fixed \(H=H_N\), the Cayley inputs \(x-iHx\) of real tests have pairwise real inner products by symmetry. Extend them to a maximal real-inner-product set. Its closed real span \(L\) has real orthogonal complement \(iL\), by maximality. The conjugation \(K\) given by reflection in \(L\) fixes the inputs. Then \(J_0 K\) is unitary and takes \(x-iHx\) to \(x+iHx\) on all tests. Its inverse Cayley graph is single-valued by density of tests and is self-adjoint, as proved by the adjoint graph calculation in [GraphKinematicsExtension](GraphKinematicsExtension.lean). The existence statement makes no uniqueness claim.

There is also a spatially compatible **choice** for the explicit model. The following measurable selection argument is outside Lean. On the material Hilbert space of \(q_0,\phi_0\) repeat (6)–(9) using just the vertical law and a real material lapse \(M\in C^{34}\). Use profiles with all fiber derivatives, \(C^{34}\) in space including these mixed derivatives, with the same polynomial bounds. The argument still applies since it uses at most 34 spatial derivatives. The operator on each fixed test depends continuously on \(M\) in this norm. For fixed \(g\) the physical tests in material variables belong to this class, and \(M=N\circ g\). The material images of these tests under the normal operator are jointly measurable and square integrable. Here are details ensuring that this assertion and the extension choice require no continuity of arbitrary test factors of \(g\).

* Choose a countable family of real material cylinder tests dense in the graph on tests for **each** \(M\). For a given test cut its local profiles off on successively larger compact sets of \((q,q^{-1},\phi)\), using smooth cutoffs in \((\|q\|^2+\|q^{-1}\|^2+|\phi|^2)/R^2\), and similarly for the outer arguments. All derivatives of any one fixed order retain uniform polynomial bounds as \(R\) increases. On compact sets use countable smooth approximants in the required finite derivative norms, by mollifying and taking finite rational approximations with compact supports inside the positive cone. For instance, use translates and scales of a fixed bump on rational boxes and approximate the convolution integrals by Riemann sums. Take errors below \(1/R\) on all space through mixed orders \(34\) in space and \(R\) in the values, increasing the compact supports slightly. In a fixed chart the values and the lifted vertical velocities of the difference tend uniformly to zero, including their first parameter differentials. Apply (9) to the **difference** using its difference velocity. The summable polynomial bounds permit passage over all charts. This gives graph convergence including the multiplication potential. For \(g\)-dependent transformed tests choose the first countable compact approximant meeting the finite tolerances, which is measurable by compact suprema. Borel scalar factors of \(g\) can be kept outside. The same bounds, now polynomial also in the spatial chart, give square integrability. Fubini and (7) identify the material output with the physical one.
* Apply complex Gram–Schmidt to the countable list of real Cayley inputs, recording zero whenever the residual vanishes. All coefficients on this list are real. Orthogonally project a fixed countable dense sequence of material vectors off their closed complex span, then apply complex Gram–Schmidt to the residual sequence. Projection is the limit of the finite basis expansions. The two lists give a complex orthonormal basis after dropping zeros. Conjugating coefficients defines \(K_M\) fixing all the real inputs by graph density. All operations are measurable in \(M\), including the zero tests and limits.
* On the product space apply the unitary \(J_0K_{N\circ g}\) fiberwise. Its inverse is also measurable and unitary. The same inverse Cayley argument gives a self-adjoint extension of the physical operator. Under spatial change \(h\), the parameter is unchanged because \((N\circ h^{-1})\circ(hg)=N\circ g\). The spatial likelihood is scalar on this fiber. Hence this choice obeys (11) also for the extensions. Linearity in lapse is asserted on the common test algebra only.

## 6. The remaining failure is intrinsic to these normals

A first test uses the recovered spatial position. Real bounded functions of \(g\) have zero kinetic derivative, hence commute with \(H_N\) on the test algebra. Use \(p=\cos((g0)_0)\), \(r=\sin((g0)_0)\) and the lapse pair \(\cos x_0,\sin x_0\). The required structure shift is \(q^{-1}dx_0\). Its action rotates \((p,r)\) with speed \(q^{00}(g0)>0\), up to an overall convention. In the two orders of testing, any common extra term on the input cancels, while the positive speed survives since \(p^2+r^2=1\). The weak normal bracket is symmetric under that exchange. `Positions.marker_obstruction` proves the contradiction. This tests a necessary action on markers if that action is required. It does not assert existence of a differentiable flow for the field-dependent shift in this representation.

More decisively, take only the ordinary volume insertions \(F_p\) with **no** marker tested. `Positions.local_current` shows that the vector \(H_N J(F_p a)-F_p H_N J a\) depends only on \(Np\), even with the potential. This follows from (7) and (6). The algebra includes \(\int v^2\) and \(\int((1+\cos x_0)v q^{00})^2\). By `Charted.positions` these multiply the normal outputs, supplying the required second moments. Apply [LapseShell](LapseShell.md) at \(L=1+\cos x_0,\ M=\sin x_0\). For **every** nonzero test vector \(Ja\) and every fixed real \(\beta\), `Charted.local_failure` gives smooth \(p,l\) with
\[
\begin{split}
 \operatorname{Re}\big(\langle H_LJ(F_p a),H_MJ(F_l a)\rangle
 -\langle H_MJ(F_p a),H_LJ(F_l a)\rangle\big)
 \ne \frac{\beta}{2}\int (F_p D(l)-D(p)F_l)|Ja|^2\,d\mu,\\
 D(p)=-\int L v\sum_j q^{j0}\partial_j p\,dx.
\end{split}
\]
Thus restricting to the ordinary positions or changing the real multiplication potential or the self-adjoint extension does not fix this bracket. One must alter at least a kinematical hypothesis such as equality of the contracted currents, the common position domains or the target normal bracket. The proof neither defines products of two normal generators nor excludes constructions dropping those hypotheses.

The shared domain is stable under position multiplication. Normal outputs are in every indicated position domain. They are **not** asserted to be tests or in a second normal domain. In particular the status of \(V_N\) as a multiplication potential in (7) does not place curvature insertions in the differentiated algebra (6). Sharp point evaluations, nonsmeared canonical momenta, an invariant domain for all operator words and a solution of all ADM constraints are outside these conclusions.


## 7. Additional domain tests and follow-up

The final modules provide **necessary conditions** for an extra observable to belong to the minimal adjoint domain. The follow-up below adds the curvature-specific data.

* `Positions.Variation.closable` shows that if real test approximations converge in value, potential product and every contracted first variation, adjoint membership forces the limit derivation to be closable for convergence after each fixed position weight.
* `Mode.detect` uses quadratic probes pairing the Fourier modes at \(-nk\) and \((n+m)k\). Given the indicated bounded atomic expansions after scaling values by \(n^6\) and derivatives by \(n^4\), membership forces the product of the two leading amplitudes to vanish at each mark. Each fixed offset \(m\) extracts one Fourier moment of those products.
* `Curvature.kinetic` and `Curvature.inject` compute the algebraic contracted Ricci symbol and distinguish every nonzero marked tensor by finitely many directions and component sums. At Hessian equal to the metric the symbol is minus one half the tensor.

[GraphCurvature](GraphCurvature.md) supplies the approximants and the expansion for the classical curvature potential. It characterizes the ordered product on the constant by disjointness of lapse values. [GraphSkew](GraphSkew.md) tests the difference of orders, including the failure probability for a loop. [GraphSmearing](GraphSmearing.md) treats smooth two-point kernels. The conclusions use the particular law, potential and ordering of this construction.
