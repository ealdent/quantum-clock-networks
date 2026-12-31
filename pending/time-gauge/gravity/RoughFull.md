# Positive metric kinematics with all local affine momenta in three spatial dimensions

**Research note and proof proposal.** The construction treats all nine mixed-index momenta, including all traceless directions. [MovingGauge](MovingGauge.md) supplies additional estimates and lists the parts formalized in Lean. The infinite-dimensional change of coordinates and the claimed quasi-invariance of the specific law still require an independent analytical audit. It uses an ordinary covariant projection-valued measurement on a separable Hilbert space. The proof below is analytical and has not been checked in Lean. The Hamiltonian constraint is outside the result.

## Statement

Use the flat coordinates of \(T^3=\mathbb R^3/(2\pi\mathbb Z)^3\) to define the Sobolev norms and let
\[
 \mathcal Q=H^{10}(T^3,\operatorname{Sym}^+_3)\times H^{10}(T^3,\mathbb R).
\]
The first factor is the open cone of everywhere positive definite fields. Write \(z=(q,\phi)\), \(v=\sqrt{\det q}\). Consider active spatial transport and internal changes
\[
 T_g z=((g^{-1})^*q,\phi\circ g^{-1}),\qquad
 S_{B,b}z=(BqB^{\mathsf T},\phi+b).
\]
Here \(g\) is a smooth spatial diffeomorphism, \(B\) is a smooth field of invertible real \(3\times3\) matrices on covector components, and \(b\) is a smooth real scalar. Internal changes are kinematic transformations. They need not be gauge symmetries of the Hamiltonian.

**Claim.** A full-support Borel probability \(\mu\) exists on \(\mathcal Q\) whose null sets are preserved in both directions by every such map, even for \(g\) of class \(C^{24}\) and \(B,b\) of class \(C^{23}\). Its scalar curvature belongs to \(H^8\setminus H^9\) almost surely. On \(L^2(\mathcal Q,\mu)\) one obtains the following properties.

- The metric, inverse, volume, inverse volume and scalar have ordinary joint multiplication observables. Each sample admits classical spatial derivatives through order eight. Uniform ellipticity holds separately for each sample. Full support prevents a common positive spectral lower bound.
- The exact, strongly continuous unitary action has a common invariant dense domain for all smooth infinitesimal generators and smoothly smeared field products. The affine generators obey the mixed-index metric algebra in [Klauder, equation (1)](https://arxiv.org/pdf/gr-qc/0110098#page=2), with the factor \(1/2\) fixed below.
- Log total volume and the volume-weighted mean scalar give an exact \(L^2(\mathbb R^2)\) factor. Spatial diffeomorphisms and **every** local determinant-one matrix transformation act only on the complementary factor.
- For the positive Fourier sum of momentum squares with weights \(\langle k\rangle^{-2p}\), this measure class has an exact threshold \(p=27/2\). Above it a dense finite-energy domain exists for all matrix components and the scalar together. At or below it even one diagonal traceless component has infinite energy on every nonzero state. The unrenormalized positive scalar kinetic energy still diverges with the actual inverse-volume weight. The indefinite gravitational Hamiltonian permits additional cancellations.

The construction makes a choice of measure class and regularity. Full support means every nonempty open subset of this cone has positive probability. It does not imply equivalence to other full-support measures. A sequence of smooth traceless transformations converging to the identity in \(H^{10}\) can even have unitaries converging weakly to zero. The topology of the symmetry group matters.

## 1. The group law and why two regularities are needed

Let \(s=18\) and \(r=10\). Use the Hilbert topological group of triples \((F,A,c)\) representing \(T_F S_{A,c}\), with \(F\) an \(H^s\) diffeomorphism, \(A\in H^r(T^3,\mathrm{GL}^+(3))\), and \(c\in H^r\). For \(J=DF\), put
\[
 \rho_F(B)=J^{\mathsf T}(B\circ F)J^{-\mathsf T}.
\]
Indeed, at \(x=F(y)\) a transported metric is \(J(y)^{-\mathsf T}q(y)J(y)^{-1}\). Moving a matrix multiplier past transport therefore gives
\[
 (g,B,b)(F,A,c)=(g\circ F,\ \rho_F(B)A,\ c+b\circ F).
\]
This is a left action. In particular \(A\) is multiplied on the left, and its derivative never enters \(\rho_F\). The measured outcome from a triple acting on \((I,0)\) is
\[
 \pi(F,A,c)=((F^{-1})^*(AA^{\mathsf T}),c\circ F^{-1}).
\]
At the observation point the covector frame is \(J^{-\mathsf T}A\) evaluated at \(F^{-1}(x)\). No frame orientation or orthogonal factor needs to be measured.

The group and this map are continuous by Sobolev multiplication and composition. [Inci, Kappeler and Topalov, Theorem 1.2](https://arxiv.org/pdf/1107.0488#page=5) applies on closed manifolds at integer exponents greater than \(3/2+1\). Use the lower exponent when composing fields of different regularities. Reflections give the opposite orientation component. Smooth elements are dense by approximation and the openness of the diffeomorphism and invertibility conditions.

## 2. Two local charts with a four-derivative gain

Write \(D_8=\sum_{j=1}^3\partial_j^8\) and use the normalized spatial average for the constant mode. The argument follows the finite-order cancellation strategy of [Shavgulidze, §2, Theorem 2.2](https://www.mathnet.ru/eng/tm981). The following charts and estimates provide a separate Sobolev argument for this group.

### Diffeomorphism chart

For a lift \(F(x)=x+u(x)\) near the identity, let \(P_{F,x}(z)\) be the fourth Taylor polynomial at zero of \(F^{-1}(F(x)+z)-x\). Put
\[
 \mathcal F(F)=\operatorname{avg} u+
 \sum_j 8!\,[t^8]P_{F,x}\big(F(x+t e_j)-F(x)\big).
\]
The polynomial coefficients depend only on derivatives through four and the inverse Jacobian. At the identity the differential is \(\operatorname{avg}+D_8\). Indeed the first variation of the polynomial coefficients, evaluated on the unperturbed straight increment, has degree at most four. For a smooth \(g\), put \(Z(z)=g(F(x)+z)-g(F(x))\). The inverse identity gives
\[
 P_{gF,x}(Z(z))-P_{F,x}(z)=O(|z|^5).
\]
Every monomial contributing to degree eight after substitution contains at least five increments. Each individual increment needs order at most four. Hence \(\mathcal F(gF)-\mathcal F(F)\) depends on derivatives of \(F\) through order four and of \(g\) through order eight, with an additional scalar mean term in each component. It maps into \(H^{s-4}\).

### Matrix chart

For each direction \(j\) define
\[
 P_{A,j}(t)=\sum_{i=0}^4\frac{\partial_j^i(A^{-1})(x)}{i!}t^i,\qquad
 \mathcal A(A)=\operatorname{avg}(A-I)+
 \sum_j8!\,[t^8]P_{A,j}(t) A(x+t e_j).
\]
The differential at \(I\) is again \(\operatorname{avg}+D_8\) on every entry. The variation of \(P\) alone has degree at most four. For any multiplier \(D\), the identity \((DA)^{-1}=A^{-1}D^{-1}\) gives
\[
 P_{DA,j}(t)D(x+t e_j)-P_{A,j}(t)=O(t^5).
\]
Multiply this difference **on the right** by \(A(x+t e_j)\). The order-eight coefficient now uses at most three derivatives of the last factor and at most four from either truncated polynomial. The multipliers contribute at most eight derivatives of \(D\). This proves a gain of four in the variable \(A\) without interchanging factors. It applies to noncommuting and spatially varying traceless directions.

For each chart, the derivative at the identity has symbol 1 at zero and \(\sum k_j^8\) at nonzero frequencies. It is an isomorphism \(H^a\to H^{a-8}\) for \(a=s,r\). The charts are locally analytic by the Sobolev algebra estimates and analytic matrix inversion, so the Banach inverse theorem gives locally analytic inverses. The coefficient calculations extend from smooth inputs by continuity.

### The mixed estimate

In the three chart coordinates \(X=(\mathcal F(F),\mathcal A(A),c)\), set
\[
 E=H^{s-8}(\mathbb R^3)\oplus H^{r-8}(\mathbb R^{3\times3})\oplus H^r(\mathbb R)
\]
where all fields are on the torus and the parentheses denote the target. Use \(E_{+j}\) for the space with \(j\) added to each exponent. Left translation in any overlap has the form \(L(X)=X+K(X)\).

| Component | Base space | Required range of the correction | Reason |
|---|---|---|---|
| Spatial map | \(H^{10}\) | \(H^{14}\) | The first cancellation uses at most four derivatives of \(F\). |
| Frame | \(H^2\) | \(H^6\) | The second uses at most four derivatives of \(A\) and eight of \(D=\rho_F(B)\). Here \(D\in H^{17}\), more than the required \(H^{14}\). |
| Scalar | \(H^{10}\) | \(H^{14}\) | \(b\circ F\in H^{18}\). |

In general it suffices here that \(s-1\ge r+4\). Equal regularities would lose the gain through the Jacobian of \(F\). For smooth translating data, \(K:E\to E_{+4}\) is locally smooth. Set \(G_*=\{(g,B,b):g\in\mathrm{Diff}^{24}, B,b\in C^{23}\}\), retaining the restrictions on the targets. The one-derivative difference is essential for the stated finite group law because the conjugation uses \(Dg\). This is a Polish topological group and is closed under inversion. Its left translations in the Sobolev chart at \((18,10)\) are at least \(C^1\) with the indicated gain, including the inverse translations. The spatial correction needs at most \(8+14+1=23\) derivatives of \(g\) after one input derivative. The matrix coefficient \(\rho_F(B)\) is \(C^1\) into \(H^{17}\) by the product rule and composition with the fixed \(C^{23}\) outer function.

## 3. A single measure class

Give the three chart components independent centered Gaussians with covariance \(C=(1-\Delta)^{-2}\) **relative to the Hilbert norm of \(E\)**. In three dimensions \(\sum_{k\in\mathbb Z^3}(1+|k|^2)^{-2}<\infty\). Thus \(\gamma\) has full support, its Cameron–Martin space is \(E_{+2}\), and \(\operatorname{ran} C=E_{+4}\). The embedding \(E_{+4}\to E\) is trace class. On every overlap \(DK|_{E_{+2}}\) is Hilbert–Schmidt, continuously in that norm, by factoring through \(E_{+2}\hookrightarrow E\). The inverse overlap has the same property and the chain rule proves invertibility on \(E_{+2}\).

These are the hypotheses of [Ramer, On nonlinear transformations of Gaussian measures](https://doi.org/10.1016/0022-1236(74)90017-2), as explicitly stated in [Proposition 2.1 of Oh, Tsutsumi and Tzvetkov](https://www.pure.ed.ac.uk/ws/portalfiles/portal/82087278/OTsTz3NLSrevised3.pdf#page=10). A convenient stronger formula here uses the ordinary Fredholm determinant
\[
 \gamma(L\,dX)=J_L(X)\gamma(dX),\qquad
 J_L=|\det_E(I+DK)|\exp\!\left[-\langle X,C^{-1}K\rangle_E
 -\tfrac12\|K\|_{E_{+2}}^2\right].
\]
Here the left side means the measure of images, so the sign in the exponential follows directly from the finite-dimensional Gaussian density.

**Verification of the formula.** Localize around any point by extending \(K\) as its affine Taylor approximation plus the Taylor remainder times a small smooth ball cutoff. The supremum of the derivative of the cut-off remainder in \(E\)-operator norm can be made arbitrarily small by shrinking the ball. The affine perturbation of the identity is invertible with compact linear correction. Thus the resulting map and \(L_n=I+P_nK\), for large orthogonal Fourier projections \(P_n\) commuting with \(C\), are global diffeomorphisms with uniformly Lipschitz inverses by contraction. Condition on the untouched Fourier coefficients and apply ordinary change of variables in the first \(n\) modes. The finite determinant is the Fredholm determinant for \(P_nDK\). Its perturbation converges in trace norm, \(C^{-1}P_nK\to C^{-1}K\), and inverses converge pointwise by the uniform Lipschitz bound. For bounded continuous tests \(f\) supported on bounded balls use
\(\int f J_{L_n}\,d\gamma=\int f\circ L_n^{-1}\,d\gamma\).
The Jacobians on these balls are uniformly bounded by the trace and covariance-range estimates. Dominated convergence and localization give the formula. The density is strictly positive.

**Globalization.** Restrict the chart Gaussian to a small open chart ball and normalize. Take a convex mixture of its left translates by a countable dense family of smooth triples with every weight positive. These translated chart balls cover the Sobolev group. A Borel set is null precisely when its preimage is Gaussian-null in each chart. In comparing chart \(i\) to chart \(j\) after any \(h\in G_*\), the transition is left multiplication by \(l_j^{-1}h l_i\in G_*\). Apply the overlap formula on each of the countably many intersections, then repeat with \(h^{-1}\). This proves quasi-invariance of the mixture \(\nu\) for all \(G_*\), with no countability restriction on \(h\).

Set \(\mu=\pi_*\nu\). Equivariance gives the same null-set property on outcomes. All fibers have a representative since \((\mathrm{id},q^{1/2},\phi)\) maps to \((q,\phi)\), using smooth matrix functional calculus on the positive cone. Continuity and surjectivity give full support. The point-evaluation sigma algebra agrees with the Borel algebra by injectivity of the continuous evaluation map on a countable dense set and the standard Borel isomorphism theorem. The same construction covers reversing spatial maps by including their chart centers. A negative-determinant field \(B\) has constant sign on the connected torus. In dimension three replace it by \(-B\), which acts identically on \(q\). This defines a homomorphism compatible with \(\rho_F\). The additional central sign is invisible, as expected.

This is a left measure class on the group followed by an equivariant pushforward. No simultaneous right quasi-invariance is required. In particular [Pickrell, Conjecture 3.2](https://arxiv.org/pdf/0711.0410#page=9) concerns **heat kernels with left and right translations**. It does not impose a restriction on the chart mixture. The reference law on outcomes stays fixed.

## 4. The roughness survives the coordinate changes

Here is a direct check for the matrix law itself, without an added source of rough scalar noise. In a chart put \(Y=\mathcal A(A)\). Its nine entries before restriction have independent real Gaussian Fourier laws of coordinate variance \(\langle k\rangle^{-8}\), where \(\langle k\rangle=(1+|k|^2)^{1/2}\). For \(A\in H^{10}\) the lower terms in its chart have at most seven derivatives per factor. Consequently
\[
 D_8 A=A Y+H^3,\qquad
 D_8(AA^{\mathsf T})=A(Y+Y^{\mathsf T})A^{\mathsf T}+H^3 .
\]
Here each \(+H^j\) denotes a remainder belonging to that space. With a smooth chart center or a further smooth left action, replace \(A\) on the right by \(A'=DA\) with \(D=\rho_F(B)\in H^{17}\). Terms differentiating \(D\) go into the same remainder. In particular \(D_8 \log|\det A'|=\operatorname{tr}Y+H^3\), so even the density in this frame is not \(H^{11}\) almost surely.

For curvature, the subtle point is that a random coefficient could depend on the very Fourier field whose roughness is being tested. The following uniform observation handles that dependence. Normalize Fourier volume to one. For an array \(a^{ij}_{ab}(x)\) symmetric in \(i,j\), let \(Z(a)=\sum a^{ij}_{ab}\partial_i\partial_jY_{ab}\), and let \(P_R\) project onto \(R\le |k|<2R\). Almost surely, **simultaneously for every** \(a\in H^3\), as \(R=2^n\to\infty\),
\[
 R\|P_R Z(a)\|_2^2\ \longrightarrow\
 \int_{T^3}\int_{1\le|\xi|<2}
 \frac{\sum_{ab}|\sum_{ij}a^{ij}_{ab}(x)\xi_i\xi_j|^2}{|\xi|^8}\,d\xi\,dx.
\]
To see this first take trigonometric polynomials with rational coefficients. The means converge by Parseval and a Riemann sum after each finite frequency shift. Each shell coefficient is Gaussian with variance \(O_a(R^{-4})\). Each depends on a fixed finite list of shifted frequencies, so only \(O_a(R^3)\) pairs of squared coefficients have nonzero covariance, including the reflected frequencies forced by reality. Gaussian fourth moments give total variance \(O_a(R^{-3})\) after multiplication by \(R^2\). Chebyshev and summability prove the assertion on one event for the countable family. For extension, the constant-coefficient bounds on neighboring dyadic shells and the triangle inequality give
\[
 R^{1/2}\|P_R Z(a)\|_2\le C(Y)\|a\|_{H^3}.
\]
Indeed for shifts \(|m|\le R/2\) use the shells between \(R/2\) and \(4R\) and sum \(|\widehat a(m)|\). For larger shifts use \(\|\partial^2Y\|_2\) and \(\sum_{|m|>R/2}|\widehat a(m)|\le C R^{-3/2}\|a\|_{H^3}\). Density proves the simultaneous claim. Restriction to a chart event preserves it. Thus \(Z(a)\notin H^1\) whenever its symbol does not vanish identically.

Write \(h=A'A'^{\mathsf T}\). Applying \(D_8\) to scalar curvature, all terms except the principal second derivatives of \(D_8 h\) are in \(H^1\). This follows by the product rule from \(h,h^{-1}\in H^{10}\), with at most nine derivatives on any remaining factor. The principal contraction, up to Fourier sign, is
\[
 H\longmapsto H(\xi^\sharp,\xi^\sharp)-|\xi|_h^2\operatorname{tr}_h H ,
 \qquad H=A'(Y+Y^{\mathsf T})A'^{\mathsf T},
\]
as follows from the double divergence minus the Laplacian of the trace in the [Fischer–Marsden scalar-curvature variation](https://www.cds.caltech.edu/~marsden/bib/1976/04-FiMa1976/FiMa1976.pdf#page=2). The coefficients are \(H^{10}\). Substitution of \(Y=I\) gives \(-4|\xi|_h^2\). Even restricting the symbol to traceless inputs is nonzero, by taking \(Y=uu^{\mathsf T}-|u|^2 I/3\) for \(u=A'^{\mathsf T}\xi^\sharp\ne0\). The shell test therefore forces \(D_8 R_h\notin H^1\), hence \(R_h\notin H^9\). Meanwhile \(R_h\in H^8\). Scalar curvature transports by composition with the inverse \(H^{18}\) diffeomorphism, which preserves membership in \(H^9\) in both directions. This proves the asserted intrinsic roughness on every chart and on their mixture.

There is no conflict with the smooth-outcome shear obstruction. Smooth outcomes have zero measure. All statements use a finite Sobolev exponent even though every smooth group element acts.

## 5. Unitary action and a common domain

On \(\mathscr H=L^2(\mathcal Q,\mu)\), put
\[
 E(S)=M_{\mathbf 1_S},\qquad
 (U_l\psi)(z)=\sqrt{\frac{d(l_*\mu)}{d\mu}(z)}\,\psi(l^{-1}z).
\]
The chain rule gives \(U_l U_m=U_{lm}\) and \(U_l^{-1}M_f U_l=M_{f\circ l}\), with the natural transformed domains for unbounded functions. These formulas are independent of density representatives. The representation is strongly continuous on \(G_*\). Indeed, ratios of the two masses on refining finite generating partitions give a jointly Borel version of the derivative by martingale convergence for each \(l\). This makes matrix coefficients Borel. Separability of \(\mathscr H\) gives a Borel homomorphism to the strong unitary group. It is continuous by the Baire category argument, since the preimage of a sufficiently small identity neighborhood is nonmeager by countably many translates, and its difference set contains a neighborhood of the identity.

**Dense smooth vectors.** For the simultaneous spatial, matrix and scalar action there is an explicit smoothing argument. Repeat the chart at \((s,r)=(40,32)\). Its elements belong continuously to \(G_*\). Average any vector \(\psi\) against \(U_{l(X)}\) with density a normalized smooth ball cutoff \(\chi(X)\) times the new chart Gaussian. These Bochner averages tend to \(\psi\) as the balls shrink. Under a smooth left translation \(h\) near the identity the density in the unchanged chart becomes
\[
 \chi(L_{h^{-1}}X)J_{L_{h^{-1}}}(X).
\]
The supports stay in a slightly larger ball inside the chart. On that ball the cancellation estimates and analytic inverse chart give uniform bounds for every fixed derivative order using finitely many \(C^k\) norms of the translating data. In detail, differentiate the compositions with the **outer** data at a fixed chart input. Each derivative in the translating parameters uses finitely many additional spatial derivatives of those data. For inversion of the translating element use \(d(g^{-1})[\dot g]=-\big((Dg)^{-1}\dot g\big)\circ g^{-1}\) and iterate. On a small enough ball the analytic inverse chart and its derivatives are bounded by the convergent power series on a larger ball. The trace-class inclusion \(E_{+4}\hookrightarrow E\) and the bounded map \(C^{-1}:E_{+4}\to E\) then control the Fredholm determinant derivatives in trace norm and the Gaussian exponents. Thus the translated densities are smooth in \(L^1\), by dominated differentiation. The averages have smooth orbit maps for the smooth group, proving density.

**Smeared common domain.** Let
\[
 N(z)=1+\|q\|_{H^{10}}^2+\|q^{-1}\|_{H^{10}}^2+\|\phi\|_{H^{10}}^2,\qquad
 \mathcal D=\{\psi\in\mathscr H^\infty:\psi=0\text{ a.e. on }\{N>R\}\text{ for some }R\}.
\]
A smooth bounded-support cutoff in \(N\) has norm-smooth conjugation orbit. For the integer Sobolev norm, expand the transformed squared norm and change integration variables. All group dependence is then in smooth coefficients multiplying the original jets through order ten. Near each group element the two bounds on \(N\) are uniformly comparable in both directions. On any fixed bounded \(N\)-set the coefficient estimates and Cauchy–Schwarz control every group derivative uniformly, including the cutoff derivatives. Increasing such cutoffs proves density of \(\mathcal D\). The group and all its infinitesimal generators preserve it, since a neighborhood of an element sends the support into one larger bounded \(N\)-set.

The same argument after inserting a cutoff equal to one on the support handles multiplication by smooth spatial smearings of polynomials in \(q,q^{-1},v,v^{-1},\phi\) and their spatial derivatives through order eight, including curvature potentials. The argument uses Sobolev embedding and the inverse bound to keep these pointwise expressions controlled. Smearing moves the spatial transformations onto coefficients. If point evaluations are required, use the analogous dense domain of vectors smooth for the matrix and scalar subgroup only with bounded \(N\)-support. It also contains \(\mathcal D\). On this latter domain point multipliers preserve smoothness because the subgroup does not move the observation point. Preservation of full spatial smoothness by an unsmeared point is not assumed.

Every one-parameter Stone generator has \(\mathcal D\) as a core. A dense invariant subspace in the generator domain suffices here. For instance, convolve a vector in the full domain along the flow with smooth compact time bumps tending to the identity for graph convergence. With the bump held fixed one can approximate its input in norm by vectors in \(\mathcal D\), since differentiation of the convolution acts on the bump. The convolved core vectors still belong to \(\mathcal D\) by smoothness on compact intervals and a common support bound. One may equivalently use graph-norm Riemann sums.

## 6. Exact affine algebra

Fix \(\hbar>0\) and set
\[
 U_{S_{\exp(tX/2),0}}=e^{-it\Pi_X/\hbar},\qquad
 U_{S_{I,t b}}=e^{-itP_b/\hbar},\qquad
 U_{T_{\mathrm{Fl}^{\xi}_t}}=e^{-itD_\xi/\hbar}.
\]
All smearings are real and smooth. On \(\mathcal D\) the self-adjoint generators satisfy, with tensor components understood under arbitrary smooth spatial smearings,
\[
\begin{aligned}
 [M_q,\Pi_X]&=\tfrac{i\hbar}{2}M_{Xq+qX^{\mathsf T}},&
 [\Pi_X,\Pi_Y]&=\tfrac{i\hbar}{2}\Pi_{XY-YX},\\
 [M_{q^{-1}},\Pi_X]&=-\tfrac{i\hbar}{2}M_{q^{-1}X+X^{\mathsf T}q^{-1}},&
 [M_{v^{\pm1}},\Pi_X]&=\pm\tfrac{i\hbar}{2}M_{(\operatorname{tr}X)v^{\pm1}},\\
 [M_{\phi[f]},P_b]&=i\hbar\!\int f b\,dx\ I,&
 [P_b,P_d]&=[P_b,\Pi_X]=0 .
\end{aligned}
\]
Here \(\phi[f]=\int f\phi\,dx\). Configuration multipliers commute. Scalar shifts fix the metric and frame changes fix the scalar. The affine formulas follow by differentiating the exact covariance relation and the matrix group law. In particular the parameter is \(X/2\) so \([X/2,Y/2]=[X,Y]/4\). In indices \(X_i{}^j\) tests the mixed entry \(\pi^i{}_j\). Each nonzero \(X\) acts nontrivially. A matrix with \(Xq+qX^{\mathsf T}=0\) for every positive definite \(q\) would be skew by \(q=I\), then commute with every symmetric matrix, hence vanish. A nonzero pointwise variation is detected by a localized smearing and full support. This includes the antisymmetric directions acting on anisotropic samples.

Spatial covariance has the finite form
\[
 U_{T_g}\Pi_X U_{T_g}^{-1}=\Pi_{\rho_{g^{-1}}(X)},\qquad
 U_{T_g}P_b U_{T_g}^{-1}=P_{b\circ g^{-1}}.
\]
Differentiating with the active convention gives
\[
 [D_\xi,\Pi_X]=-i\hbar\Pi_{\mathcal L_\xi X},\quad
 [D_\xi,P_b]=-i\hbar P_{\xi(b)},\quad
 [D_\xi,D_\eta]=-i\hbar D_{[\xi,\eta]_{\rm vf}}.
\]
Here \([\xi,\eta]_{\rm vf}=\xi\cdot\nabla\eta-\eta\cdot\nabla\xi\) and \(X\) acts on covectors, so \(\mathcal L_\xi X=\xi\cdot\nabla X+(D\xi)^{\mathsf T}X-X(D\xi)^{\mathsf T}\). The minus sign comes from active inverse pullback. It is also seen by differentiating \(g_*\eta\). These are exact generator identities. They do not identify \(D_\xi\) with any coincident product of metric and momentum fields.

## 7. A translation factor untouched by the traceless momenta

Define
\[
 w=\log\int v\,dx,\qquad
 c_*=\frac{\int\phi v\,dx}{\int v\,dx},\qquad
 z_0=(\bar q,\bar\phi)=(e^{-2w/3}q,\phi-c_*).
\]
Thus \(\bar v=\sqrt{\det\bar q}\) integrates to one and \(\bar\phi\) has \(\bar v\)-mean zero. These coordinates have a continuous inverse. For a constant pair \((a,b)\), the transformation \(S_{e^{a/3}I,b}\) shifts \((w,c_*)\) by \((a,b)\) and fixes \(z_0\).

Let \(\lambda\) be the joint law of these coordinates and \(\mu_0\) its marginal on \(z_0\). Average the constant translates of \(\lambda\) against any everywhere positive probability density on \(\mathbb R^2\). The average is equivalent to \(\lambda\) by quasi-invariance. Fubini shows a set is null for the average exactly when its \(\mathbb R^2\)-sections are Lebesgue-null for \(\mu_0\)-almost every shape. Consequently
\[
 \lambda\sim dw\,dc_*\otimes\mu_0,\qquad
 \mathscr H\simeq L^2(\mathbb R^2,dw\,dc_*)\otimes L^2(\mu_0).
\]
This proof needs no independence of latent constant modes, which a chart cutoff could destroy. Multiplication by the square root of the density intertwines the quasi-regular implementations. The two constant translations are ordinary Schrödinger translations with generators \(\Pi_{(2/3)I}\) and \(P_1\). Spatial transport and determinant-one frame transformations change only \(z_0\). In particular all eight traceless directions act on the second factor alone.

More generally for a local \(S_{B,b}\), set \(d=|\det B|\), \(Z=\int d\bar v\,dx\) and \(m=Z^{-1}\int d(\bar\phi+b)\bar v\,dx\). Then
\[
 (w,c_*,\bar q,\bar\phi)\mapsto
 (w+\log Z,\ c_*+m,\ Z^{-2/3}B\bar q B^{\mathsf T},\ \bar\phi+b-m).
\]
This separates the two constant shift generators while retaining the coupling of the local trace and scalar shifts to the geometry.

## 8. A sharp obstruction for positive traceless kinetic terms

This part holds **for any representation with a covariant measurement**, independently of the chart construction. It requires only one diagonal traceless current. Allow even a normalized POVM, provided the outcome \(\ell=\log q_{11}\) belongs to \(H^\sigma\) almost surely for every input state. Here \(\sigma=10\) works. Use real orthonormal trigonometric modes \(e_j\) of frequencies \(k_j\), and put
\[
 J_0=\operatorname{diag}(1,-1,0),\quad
 \Pi_j=\Pi_{e_jJ_0},\quad
 Z_j=\langle k_j\rangle^\sigma\int e_j\ell\,dx .
\]
The state unitary \(\exp(-it\Pi_j/\hbar)\) shifts \(Z_j\) by \(t\langle k_j\rangle^\sigma\), since congruence multiplies \(q_{11}\) by \(e^{t e_j}\). Assume each of these one-parameter actions is strongly continuous. No invariance of a state, differentiability of an outcome, joint moment bound or constraint equation enters.

### A quantitative bound without any moments

For a unit vector \(\psi\) let probabilities and expectations refer to its measured law. Choose \(L<\infty\) such that \(E=\{\sum_j Z_j^2\le L^2\}\) has probability at least \(15/16\), possible by the almost-sure regularity. Set \(d_j^2=\mathbb E[1_E Z_j^2]\). Then \(\sum d_j^2\le L^2\). If \(d_j=0\), a point atom of mass at least \(15/16\) at zero would be displaced by every nonzero shift, contradicting continuity. Otherwise Markov on \(E\) gives
\[
 \Pr_\psi(|Z_j|\le 4d_j)\ge 7/8.
\]
At \(t_j=9d_j\langle k_j\rangle^{-\sigma}\) the probability of this interval is at most \(1/8\), by the disjointness of the two intervals. A change of probability for an effect \(0\le P\le I\) is bounded by twice the norm distance between unit vectors. Hence the distance is at least \(3/8\). The Stone estimate gives
\[
 \|\Pi_j\psi\|\ \ge\ \frac{\hbar\langle k_j\rangle^\sigma}{24d_j}.
\]
Use the extended value \(+\infty\) outside the generator domain. Cauchy–Schwarz now implies for every finite set \(F\) and positive weights \(w_j\)
\[
 \boxed{\displaystyle
 \sum_{j\in F}w_j\|\Pi_j\psi\|^2\ \ge\
 \frac{\hbar^2}{576L^2}
 \left(\sum_{j\in F}\sqrt{w_j}\,\langle k_j\rangle^\sigma\right)^2 .}
\]
In three dimensions, weights \(w_j=\langle k_j\rangle^{-2p}\) therefore give infinite energy on **every nonzero vector whenever \(p\le\sigma+3\)**. At \(\sigma=10\) this includes \(p=13\). The lower bound for all frequencies through \(N\) grows at least as \(N^{2(13-p)}\) for \(p<13\) and as \((\log N)^2\) at equality. For the unsuppressed positive sum the lower bound is of order \(N^{26}\). The constant depends on the state. The argument also holds for \(\sigma=0\) if the only assumption is square-integrable log metric on each sample.

### Endpoint in the proposed measure class

For this law the dyadic projections \(P_R\) of §4 satisfy the stronger almost-sure bound
\[
 \sup_{R=1,2,4,\ldots} R^{21/2}\|P_R\ell\|_2<\infty .
\]
Here are the details to avoid assuming membership at a limiting Sobolev exponent. Section 4 applied to constant coefficient arrays gives \(\sup_R R^{5/2}\|P_R Y\|_2<\infty\), by using the Laplacian on each entry. A linear operator bounded \(H^a\to H^b\) and \(H^{a+1}\to H^{b+1}\) transfers a dyadic bound at \(a+1/2\) to the one at \(b+1/2\). For output shell \(R\), use the second estimate on input shells \(N\le R\) and the first on \(N>R\). The two geometric sums are bounded by constants times \(R^{-b-1/2}\), treating the zero mode separately. Apply this first to multiplication by \(A'\) and its transpose at \(a=b=2\) in the identity for \(D_8 h\). Inverting the elliptic multiplier on nonzero modes gives the bound at \(10+1/2\) for \(h\). Apply it next to the fixed tensor transport at \(a=b=10\), which is bounded also at order eleven since \(F\in H^{18}\). Finally use \(D_8\ell=q_{11}^{-1} D_8 q_{11}+H^3\) and the same multiplication estimate. These are samplewise bounds, valid without independence of the coefficients.

Repeat the probability argument with \(\sigma=21/2\) and a single event of probability at least \(15/16\) on which **every shell** has \(\sum_{j\text{ in shell}}Z_j^2\le L^2\). The Cauchy–Schwarz bound applies separately on each shell, giving energy at least \(c_\psi R^{27-2p}\) there. Thus every nonzero state has infinite energy for \(p\le27/2\), with at least logarithmic divergence at equality. For \(p=0\) the lower bound grows at least as \(N^{27}\) through frequency \(N\).

### The scalar kinetic term with the actual inverse volume

The same estimates hold with \(\ell=\phi\) and \(\Pi_j=P_{e_j}\), since these shifts act additively on \(\phi\). The scalar chart component \(c\) has coordinate Fourier variance \(\langle k\rangle^{-24}\). The expected value of \(R^{21}\|P_R c\|_2^2\) is bounded and the variance is \(O(R^{-3})\) by summing independent Gaussian squares. This proves the same almost-sure dyadic bound. Translation of the chart adds an \(H^{18}\) term and composition preserves the bound as above.

For a strictly positive smooth lapse \(N\) and frequency cutoff \(K\), consider the unrenormalized nonnegative expression
\[
 \mathcal T_K(\psi)=\int_{\mathcal Q}\!\int_{T^3}
 \frac{N(x)}{2v_z(x)}
 \left|\sum_{|k_j|\le K} e_j(x)(P_{e_j}\psi)(z)\right|^2 dx\,d\mu(z).
\]
For nonzero \(\psi\) choose \(M<\infty\) with \(Q_M\psi\ne0\), where \(Q_M\) multiplies by the event \(\max_x v_z(x)\le M\). It commutes with every scalar shift and hence with their generators on their domains. Restrict to that event and apply Parseval to obtain
\[
 \mathcal T_K(\psi)\ \ge\ \frac{\min N}{2M}
 \sum_{|k_j|\le K}\|P_{e_j}Q_M\psi\|^2 .
\]
Thus this kinetic expectation diverges at least as \(K^{27}\) on any nonzero common-domain vector, with a state-dependent coefficient. The argument uses the samplewise volume bound only after localization. The same estimate holds for the displayed sum with \(\Pi_j\) in place of \(P_{e_j}\), since traceless transformations fix \(v\) too. This test is independent of any ordering between these momenta and the invariant weight. It does not control cancellations with other terms.

### Consequences for limits

When the smooth current group acts exactly, the diagonal one-parameter groups commute, hence their Stone generators strongly commute. Let \(K_N\) be the finite spectral sum of the weighted squares through frequency \(N\). In the divergent range the projections \(\mathbf1_{[0,M]}(K_N)\) decrease strongly to zero for every finite \(M\). A vector in the intersection would have all partial energies bounded by \(M\|\psi\|^2\). Splitting the spectral integral at \(M\) proves \((I+K_N)^{-1}\to0\) strongly. There is no positive self-adjoint strong resolvent limit of this sum on a nonzero reducing sector.

There is a separate discontinuity in the configuration topology. Fix \(\sigma=10\). For each fixed \(\tau\ne0\), shifts of \(Z_j\) by \(\tau\) separate the original and shifted laws asymptotically, since \(Z_j\to0\) almost surely. The event \(|Z_j|<|\tau|/2\) has probabilities tending to one and zero. Cauchy–Schwarz for its effect and complement forces the overlap with \(\exp[-i\tau\langle k_j\rangle^{-10}\Pi_j/\hbar]\psi\) to vanish. Polarization gives weak operator convergence to zero. On the separable space take a diagonal subsequence with \(\tau=1/m\) and \(j=j(m)\) large for the first \(m\) members of a countable dense test family. The corresponding smooth determinant-one matrices approach \(I\) in \(H^{10}\), yet their unitaries go weakly to zero. This is compatible with strong continuity in the smoother group topology.

## 9. Matching positive estimate for the full affine action

For each \(p>27/2\) the same representation has a dense domain of finite weighted energy. It is enough to work with an equivalent probability. In §3 replace the chart ball restriction by \(\chi^2\gamma\), where \(\chi\) is a nonnegative smooth bump strictly positive inside that ball, zero outside it, with bounded derivatives and \(\int\chi^2 d\gamma=1\). Use a ball whose closure fits in a slightly larger chart. Positive changes of the countable mixture weights preserve the measure class. Multiplication by the square root of the density intertwines the quasi-regular actions.

**One translated chart.** Write its center as \(l_i=(g_i,B_i,b_i)\). Conjugating the flow \(S_{\exp(tX/2),0}\) back through the center leaves a pure matrix flow generated by \(B_i^{-1}\rho_{g_i}(X)B_i/2\). Thus in the underlying chart it changes only the matrix coordinate \(Y\), through multiplication of \(A\) by the exponential of \(tD\), with
\[
 D=\tfrac12\rho_F(B_i^{-1}\rho_{g_i}(X)B_i),\qquad
 \|D\|_{H^{12}}\le C_i\|X\|_{H^{12}}.
\]
The bound is uniform on the small chart ball by the chain rule for composition with \(F\) and the uniform Jacobian bounds there. Let \(V_X\) be the velocity in \(Y\) at zero. Differentiating the cancellation identity of §2 gives
\[
 \|V_X\|_{H^4}+\|D_Y V_X\|_{H^2\to H^4}\le C_i\|X\|_{H^{12}} .
\]
Indeed the matrix action uses at most eight derivatives of \(D\) and four of \(A\). The inverse matrix chart maps \(H^2\) variations to \(H^{10}\) variations with bounded derivative on this ball. The matrix Gaussian has base space \(H^2\) and Cameron–Martin space \(H^4\). Restricted to \(H^4\), the derivative is Hilbert–Schmidt with the same bound by the Hilbert–Schmidt embedding \(H^4\to H^2\). No differentiation in \(F\) enters the divergence of this vertical flow.

**Why two derivatives suffice in the estimate.** At each fixed smooth \(X\), differentiate the square root of the transported chart density relative to \(\gamma\) at zero using §3. This gives
\[
 -D_Y\chi\,V_X-\tfrac12\chi\,\operatorname{div}_\gamma V_X
 =-\tfrac12\big(D_Y\chi\,V_X+\operatorname{div}_\gamma(\chi V_X)\big).
\]
For fixed \(X\) this differentiation in \(L^2\) is justified by the stronger four-derivative gain and the slightly larger chart. To estimate the result uniformly use
\[
 \|\operatorname{div}_\gamma W\|_2^2
 \le \int \big(\|W\|_{H^4}^2+
      \|D_{H^4}W\|_{\mathrm{HS}}^2\big)\,d\gamma,\qquad W=\chi V_X.
\]
For completeness, project the output to finitely many whitened matrix coordinates, conditioning on everything else. Two Gaussian integrations by parts give the squared divergence integral as the integral of \(\sum_i W_i^2+\sum_{ij}\partial_i W_j\,\partial_j W_i\), bounded by the displayed expression. Pass to the limit by Fatou. For each fixed smooth \(X\) the projected divergences converge to \(\operatorname{tr}D_YW-\langle Y,C^{-1}W\rangle_{H^2}\) by the same trace-class and covariance-range bounds as in §3. Hence the norm of the square-root derivative is at most \(C_i'\|X\|_{H^{12}}\), with no high-frequency loss from taking a pointwise determinant estimate.

**Mixture and outcome.** For the Hellinger distance defined as the \(L^2\) distance of square roots, this yields a bound \(C_i' |t|\|X\|_{H^{12}}\) for the distance from the original translated chart law to its time-\(t\) translate. Subdivide into \(n\) equal times and use invariance of this distance under measurable bijections to pass from the derivative at zero to arbitrary \(t\). Choose positive mixture weights \(\alpha_i\) with \(\sum\alpha_i(C_i')^2<\infty\). Squared Hellinger distance contracts under measurable maps by conditional Cauchy–Schwarz. Apply this first to forgetting the mixture label and then to \(\pi\). For the resulting equivalent outcome measure,
\[
 \|(U_{S_{\exp(tX/2),0}}-I)1\|_2\le C|t|\|X\|_{H^{12}} .
\]
The spectral theorem and Fatou give \(1\in\operatorname{Dom}\Pi_X\) and \(\|\Pi_X1\|\le\hbar C\|X\|_{H^{12}}\). The same estimate with a vector-dependent constant holds for every smooth compactly supported function of finitely many point evaluations of the configuration. Use the product rule on the transported function times the square-root density. Along the finite-dimensional flow the derivative of the compactly supported function is bounded by a constant times \(\|X\|_\infty\). These cylinders form a dense linear span by the countable evaluation sigma algebra.

For the scalar shifts the chart velocity is \(b\circ g_i\circ F\) in the \(c\)-coordinate, independent of \(c\) and bounded in its Cameron–Martin space \(H^{12}\) by \(C_i\|b\|_{H^{12}}\). The same divergence and mixture estimates work with the larger of the two constants at each center.

Take any fixed matrix basis including the \(J_0\) direction. On this dense span the full positive sum over the basis, the scalar and the Fourier modes is finite when \(\sum_j\langle k_j\rangle^{24-2p}<\infty\), exactly \(p>27/2\). On the natural maximal finite-energy domain the sum is a closed form, since the map to the weighted Hilbert direct sum of the closed generators has a closed graph. This proves both sides of the threshold for one and the same spatially covariant measure class. The Fourier weights and Euclidean sum over components are choices of test, with no claim of spatial invariance of this form.

## 10. Scope and next test

This supplies all smooth **fixed-smearing** affine momenta, scalar translations and spatial generators on one positive Hilbert space. The affine commutators alone do not prove a pointwise operator identity \(\pi^i{}_j=p^{ik}q_{kj}\) with symmetric canonical \(p^{ik}\), nor authorize field-dependent smearing, evaluation of a momentum at a point or multiplication of two momentum distributions at coincident points. The kinetic term and normal bracket require independent control. The measure is quasi-invariant, and there is no nonzero normalizable spatially invariant vector here. Its Born law would otherwise induce an invariant law of normalized positive volume, excluded by the two finite transformations in VolumeLawFinite. A spatial quotient or rigging still requires a separate construction.

For a Hamiltonian test, first keep two spatial smoothings on affine generators and use the common domain for the finite expressions. Check the cutoff dependence of both the quadratic forms and the commutator before proposing a local limit. The two invariant coordinates are kinematic readings. Their dynamics and any direction of physical time remain undetermined.
