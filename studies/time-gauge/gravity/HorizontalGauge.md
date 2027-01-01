# The spatial bracket tests a moving material coordinate

## Which hypotheses lead to which obstruction

* [One normal](HorizontalGaugeKinetic.md) covers **any fixed nonzero smooth lapse**, including sign changes. Its ADM kinetic double commutator fails already with one bounded metric insertion and countably many individual bounded averages on any nontrivial subspace stable under those averages. There is no spatial assumption or restriction to vertical operators. See `Kinetic.Bounded.Primitive.no_local` and `Kinetic.Bounded.Patch.Localized.waves` in the Lean suite. A form version with polynomial tests needs just one vector.
* [Canonical momentum](HorizontalGaugeCanonical.md) computes the first variation of the transport estimator for the ADM kinetic motion with prescribed smooth lapse and smooth canonical momentum. The volume, directional and mixed powers require \(N\pi=0\), even for traceless momentum. [Fine scales](HorizontalGaugeTail.md) proves the underlying measurement relation, a distinct obstruction for smooth additive velocities, and the corresponding weak test.
* **Two normals** below use only the hypersurface bracket with the given spatial regularization. This test drops the kinetic-symbol hypothesis and uses a larger domain. Section 6 exhibits a nonvertical unitary kinematical motion satisfying the metric equation and identifies the failure of its bracket.

All results concern the particular position measure class in [MovingGauge](MovingGauge.md). The continuum Sobolev and probabilistic input is justified analytically. The Lean files separate it from the algebraic, Hilbert-space and conditional limit arguments.

## Two normals on the full smooth domain

For the rough positive metric law in [MovingGauge](MovingGauge.md), take the full common domain of smooth vectors of bounded Sobolev support for the spatial, affine and optional scalar actions. Fix **one** nonconstant smooth real lapse \(f\). Use the symmetrically ordered finite spatial forms below for the structure shift of \(1,f\), with ordinary positive Fourier averaging of the inverse metric.

**No two symmetric normal operators defined on that domain can have the required commutator there, even as a limit of matrix elements of forms.** This allows the normal operators to mix the recovered density sectors arbitrarily. It requires no candidate formula, positive energy, products of unbounded operators, or assumption that the normals act by differentiating configurations.

The obstruction comes from two different spatial regularities. The metric determines a material coordinate \(g\), up to rigid motions of its source. That coordinate is smoother than the metric. Its prescribed change under the structure shift contains a full shell of the rough metric. There are bounded real multipliers \(T_R\), with \(\|T_R\|\le R^{-5/2}/2\), for which the spatial form at \((T_R\psi,\psi)\) stays away from zero as the regulator is removed and then \(R\) grows. On a suitable nonzero smooth \(\psi\), all orbit derivatives of these vectors are small too. Symmetry and the closed graph theorem force the two normal outputs to go to zero.

There is a separate conclusion on smaller domains. A matching form there must pay at least order \(R^{5/2}\) in the sum of the normal graph norms on the **unscaled** probes. Section 6 gives an explicit nonvertical normal velocity and a test for more general ones.

The analysis of the particular torus law below is a written proof using the chart and density recovery in [MovingGauge](MovingGauge.md). [HorizontalGauge](HorizontalGauge.lean) checks the geometric rigidity, the velocity and shell tests, the passage from deterministic second moments to random coefficients, and the operator implications. Section 7 specifies the exact boundary.

## 1. Recovering the moving coordinates from positions

Use the real \(2\pi\)-periodic torus with normalized Lebesgue measure. Take \(d=4\) or \(8\), integers \(r\ge d+2\), \(s\ge r+3\). In one of the smooth translates of the chart of MovingGauge write
\[
 g=g_i\circ F,\quad h=g^{-1},\quad A'=(DF)^\top(B_i\circ F)(DF)^{-\top}A,\quad
 q=h^*\bar q,\quad \bar q=A'A'^\top,\quad \bar b=\bar q^{-1}.
\]
Here \(g,h\) have order \(H^s\), and \(q,q^{-1},\bar q,\bar b,A'\) have order \(H^r\). The scalar field can be omitted. All readings constructed below live on the **observed metric**.

Equation (5) of MovingGauge gives a measurable position statistic with value \(C(Dh(x)u)\) a.e. in \((x,u)\), almost surely. The profile \(C\) is continuous, positive off the origin, homogeneous of degree \(2r+1\) and invariant under all signed permutations. It need not be radial. Equality of two tables a.e. implies equality everywhere by continuity.

Here is why this recovers more than the determinant. If \(C(Tv)=C(v)\) for an invertible linear \(T\), take a longest vector on \(C=1\). Such a vector exists by homogeneity and compactness of the Euclidean unit sphere. Average the square lengths of its images under \(T\) over the cyclic permutations and independent sign flips. Each is at most the original square length and their mean is the original square length times \(\operatorname{tr}(T^\top T)/3\). The same bound holds for \(T^{-1}\). Expanding \(\|T^\top-T^{-1}\|_{\rm HS}^2\) gives zero. Thus equal tables of \(h_1,h_2\) imply \(D(h_2\circ h_1^{-1})\) is orthogonal everywhere. On the universal cover this map and its inverse preserve distances by integrating along segments. It is a rigid motion. Descent to the torus forces the linear isometry to preserve the integer lattice.

Consequently \(g\) is determined up to precomposition by a translation and signed permutation. All scalar expressions below are unchanged by this freedom. In particular the shell projections commute with these rigid motions. Use the isotropic Fourier Sobolev norm with weights \(\langle k\rangle^{2a}=(1+|k|^2)^a\), also on each component of tensors.

For measurability use the countable table of integrals of the arctangent of the statistic over bounded rational boxes in \((x,u)\). It detects equality a.e., and on \(h\) this table is continuous in the Sobolev topology. The joint chart law of \((q,h)\) has an increasing compact exhaustion of full measure. Indeed truncate the Gaussian tails on successive finite blocks and use the continuous chart maps on compact subsets inside their domains, then take finite unions over translates. On each compact set the continuous map to \((q,\text{table})\) has compact image. Every continuous rigid-motion invariant reading of \((q,h)\) factors continuously on this image by compactness and constancy on fibers. Paste these maps on the countable union of images and use a harmless default elsewhere. Countable suprema and level sets work by the same procedure.

For any fixed smooth spatial motion \(l\), the transformed representative is \(l\circ g\) and \(\bar q\) is unchanged. Under a smooth vertical change \(B\), \(g\) stays fixed and \(\bar q\) changes by congruence with
\[
 (Dg)^\top(B\circ g)(Dg)^{-\top}.
\]
These claims follow from the same recovery computation because left composition gives the indicated representative and smooth vertical changes add smooth log determinants. Alternatively use equivalence of the translated chart laws before projection in MovingGauge. This also applies to each fixed auxiliary group element used for smoothing, by that equivalence. No simultaneous almost-sure choice for uncountably many transformations is required.

## 2. The structure shift in material coordinates

Let \(T_l=(l^{-1})^*\) on configurations and \(U_l\) its unitary square-root implementation. Conjugation \(U_l M_F U_l^{-1}\) corresponds to \(F\circ T_l^{-1}\). The infinitesimal action used for the reading is therefore \(\delta_X g=-X\circ g,\ \delta_X\bar b=0\). Define
\[
 Y=f\circ g,\qquad D=-\bar b(dY,dY)=-|v|^2,\quad v=A'^{-1}dY.
\]
The prescribed shift is \(\beta=q^{-1}df\). Since \(\beta\circ g=Dg\,\bar b\,dY\), its frozen action gives
\[
 \delta_\beta Y=D,\qquad \delta_\beta D=W=-2\bar b(dY,dD).                   \tag{1}
\]
One differentiates the observable \(D\) with the current value of the shift held fixed. These rates are computed by limits of smooth shifts in section 4. We never assume the existence of a group flow generated by a rough field-dependent vector. We have \(Y\in H^{r+3},D\in H^r,W\in H^{r-1}\). Composition here uses the Sobolev composition theorem on compact manifolds in [İnci, Kappeler and Topalov, Theorem 1.2](https://arxiv.org/pdf/1107.0488#page=5).

## 3. A nonvanishing material shell

Let \(P_R\) project to \(R\le |k|<2R\) for dyadic \(R\). Almost surely, simultaneously for all smooth \(f\),
\[
 R^{2r+1}\|P_R D\|_2^2\longrightarrow
 B^2=4c_{rd}\int |v|^4,\qquad
 c_{rd}=\int_{1\le|\xi|<2}
 \frac{d\xi}{|\xi|^{2(r-d+2)}(\sum_i\xi_i^d)^2}.                            \tag{2}
\]
For nonconstant \(f\), \(B>0\) on this common set. Also
\(\sup_R R^{r+1/2}\|P_R\bar b\|_2<\infty\).
Here and below \(B\) can vary with the configuration.

To see this put \(D_d=\sum_i\partial_i^d\), and let \(Z=\mathcal A(A)\) be the matrix chart coordinate. The order-\(d\) Taylor term is \(A^{-1}\partial_i^d A\), with lower products in \(H^{r-d+1}\). The smooth translating factor on the left of \(A\) has order \(H^{s-1}\). Thus, modulo \(H^{r-d+1}\),
\[
 D_d A'=A' Z,\quad D_d(A'^{-1})=-Z A'^{-1},\quad D_d v=-Z v,\quad
 D_d D=\sum_{ij}2v_i v_j Z_{ij}.
\]
Every lower product after Leibniz has at most \(d-1\) derivatives on each rough factor. The weighted inverse \(R^{r+1/2}P_R D_d^{-1}\) sends each remainder to \(O(R^{-1/2})\) in \(L^2\). The inverse discards the zero mode.

Compute **before** chart restriction, where the nine real entries of \(Z\) are independent centered Gaussians with Fourier powers \(\langle k\rangle^{-2(r-d+2)}\). For a deterministic rational trigonometric array \(a\) set
\[
 L_R(a)=R^{r+1/2}P_R D_d^{-1}(a:Z).
\]
Its mean square is
\[
 R^{2r+1}\sum_{R\le |k|<2R}
 \frac{\sum_{ij,m}|\widehat a_{ij}(m)|^2\langle k-m\rangle^{-2(r-d+2)}}
 {(\sum_i k_i^d)^2}.
\]
For finitely many \(m\) this tends by annular Riemann sums to \(c_{rd}\|a\|_2^2\). Each output coefficient has second moment \(O_a(R^{-3})\) and fourth moment \(O_a(R^{-6})\) by the ordinary Gaussian fourth moment. Two squared magnitudes are independent unless their finite sets of shifted input frequencies intersect up to a sign, leaving \(O_a(R^3)\) possibly correlated pairs. Hence the variance of the square norm is \(O_a(R^{-3})\), summable over dyadic \(R\). The convergence holds almost surely on the whole countable test family.

Constant tests give \(\|P_R Z\|_2\lesssim_Z R^{-(r-d+1/2)}\). On this event the norms of \(L_R:H^r\to L^2\) are bounded uniformly in \(R\). Indeed the shifts \(|m|\le R/2\) use neighboring shells of \(Z\) and the summable coefficients of \(a\). The other shifts contribute at most
\[
 C R^{r+1/2-d}\|Z\|_2\sum_{|m|>R/2}|\widehat a(m)|
 \lesssim_Z R^{2-d}\|a\|_{H^r}.
\]
Extend by density to every \(a\), then substitute the random coefficient \(2v_i v_j\). This step avoids a false independence assumption between the measured gradient and the chart noise. Its squared array norm is \(4|v|^4\). Applying the same argument to the entries of \(A'^{-\top}A'^{-1}\) gives the bound on \(\bar b\). Now restrict the joint law to the chart, take the countably many translates and project. The conclusion (2) is an invariant statement in the recovered material coordinates.

## 4. A small multiplier with a finite nonzero variation

Take \(R=4^j,\ \delta_R=R^{-5/2}\). The real inner product in the next display is in material \(L^2\). Put
\[
 \begin{split}
  a_R&=R^{r+3}P_R Y,\qquad b_R=R^{r+1/2}P_R D,\qquad c_R=R^{r-2}P_R W,\\
  \chi&=\exp(-1-\|\bar q\|_r^2-\|\bar b\|_r^2-\|Y\|_r^2),\\
  \Phi(a,b)&=\frac{\langle a,b\rangle}{1+\|a\|^2+\|b\|^2},\qquad
  T_R=\delta_R\chi\Phi(a_R,b_R).
 \end{split}
\]
We use \(T_R\) for both the reading and its multiplication operator. We have \(a_R,c_R\to0\) by Sobolev square summability and \(\|b_R\|\to B\) by (2). Also \(|T_R|\le\delta_R/2\). By (1),
\[
 \delta_\beta T_R
 =\chi\,D\Phi_{(a_R,b_R)}(b_R,c_R)
       +\delta_R\dot\chi\,\Phi(a_R,b_R)
 \longrightarrow \chi\,\frac{B^2}{1+B^2}>0,\qquad
 \dot\chi=-2\chi\langle Y,D\rangle_{H^r}.                                   \tag{3}
\]
There is no strong convergence of \(b_R\) asserted or used.

These derivatives are bounded uniformly in \(R\) and in configurations. Indeed \(|D\Phi_{(a,b)}(b,c)|\le1+\|c\|\) and \(\|W\|_{r-2}\lesssim\|\bar b\|_r^2\|Y\|_r^3\). The last bound uses \(D\) at order \(r-1\). For the gate,
\[
 |\langle Y,D\rangle_{H^r}|\lesssim\|\bar b\|_r\|Y\|_r^3 .
\]
To check the potentially lost derivative, expand the integer inner product as a sum over partial derivatives. In \(\partial^\alpha D\), \(|\alpha|=r\), the two leading terms together are \(-2\bar b(dY,d\partial^\alpha Y)\). Pair with \(\partial^\alpha Y\) and integrate once by parts to put the derivative on the transport coefficient. Its divergence is bounded by the same Sobolev norms. Every other product has at most \(r\) derivatives on each factor and at most one factor above \(r-2\), since \(r\ge6\) and the total order is at most \(r+2\). This proves the bound including the lower orders. The exponential absorbs these polynomials. In particular (3) holds in \(L^1(|\psi|^2\mu)\) for **every** Hilbert vector.

Here is the precise ordering and mode of convergence used for the constraint. Approximate \(q^{-1}\) by its product Fejér means times a scalar cutoff \(\eta(\mathcal N/n)\), where
\(\mathcal N=1+\|q\|_r^2+\|q^{-1}\|_r^2+\|\phi\|_r^2\) and \(\eta\) is smooth, between zero and one, one on \([0,1]\) and zero above 2. Write the resulting shifts as \(\beta_n=\sum_i w_{ni}(z)X_{ni}\), multiplying the real finite Fourier expansion by \(df\). These are positive tensor approximations with bounded real coefficients for each \(n\). They converge in \(H^r\) configuration by configuration. Each \(X_{ni}\) is a fixed smooth field.

Write \(V_X\) for the skew infinitesimal generator of \(U_{\exp tX}\). On a smooth vector \(\psi\) of bounded Sobolev support use the forms
\[
 W_n(T_R\psi,\psi)=\tfrac12\sum_i
 \left[\langle T_R w_{ni}\psi,V_{X_{ni}}\psi\rangle
       -\langle V_{X_{ni}}(T_R\psi),w_{ni}\psi\rangle\right] .
\]
The bracket compares this number to a fixed scalar multiple of the normal commutator form. This formulation needs no derivative of \(w_{ni}\). Conjugating the multiplier gives
\(V_X(T_R\psi)=T_R V_X\psi+(\delta_X T_R)\psi\).
Consequently
\[
 -2\operatorname{Re} W_n(T_R\psi,\psi)
 =\int \delta_{\beta_n}T_R\,|\psi|^2\,d\mu
 \xrightarrow[n\to\infty]{}
 \int \delta_\beta T_R\,|\psi|^2\,d\mu
 \xrightarrow[j\to\infty]{}
 \int \chi\,\frac{B^2}{1+B^2}|\psi|^2\,d\mu .                              \tag{4}
\]
The final number is positive for every such nonzero \(\psi\). In particular an extra imaginary multiplication term in the skew spatial generator does not repair the real part.

For details of the first limit, at fixed \(j\) the rate uses
\(\delta_X Y=-(Xf)\circ g\) in \(H^r\) and
\(\delta_X D=-2\bar b(dY,d\,\delta_X Y)\) in \(H^{r-1}\). They are continuous linear in \(X\in H^r\). On a set with \(q,q^{-1}\) bounded in \(H^r\), constants in these estimates grow at most polynomially in \(1+\|\bar q\|_r+\|\bar b\|_r\). Indeed \(\bar q=g^*q\) controls \(Dg\) and its inverse pointwise, and
\[
 D^2g=Dg\,\Gamma(\bar q)-(\Gamma(q)\circ g)(Dg,Dg).
\]
Inductively this bounds derivatives through \(r-1\) in sup norm by Sobolev embedding for the connections. One more differentiation gives order \(r\) in \(L^2\) by change of variables and the bounded Jacobian of \(h\). In the composition formula for \((Xf)\circ g\), the only term with an order \(r\) derivative of \(g\) has the first derivative of \(Xf\) as coefficient. All other terms are controlled by this same change of variables. The gate absorbs the polynomial growth. This gives an integrable bound after multiplication by \(|\psi|^2\), uniformly in \(n\) for fixed \(R\). It also justifies differentiation of the conjugate on \(\psi\) along a fixed smooth flow, by the same bound on a slightly enlarged support. For this purpose apply the difference quotient to the conjugate at \(\psi\), then use strong continuity of the group. Any other finite smearing with this classical convergence and domination gives (4).

## 5. Consequences for vector and form brackets

First, **no Hilbert vector** represents a limit of these forms on the displayed pairs since \(T_R\psi\to0\). This already rules out a vector bracket whenever these tests are allowed. No joint limit in \(n,R\) is used. For example a regulator need only agree for each fixed \(R\) as \(n\) tends to infinity.

Next suppose two symmetric operators \(H,K\) are defined on a dense complex linear domain \(\mathcal D\) containing a nonzero such \(\psi\) and all \(T_R\psi\). Matching as forms with any fixed finite normalization would require
\[
 \|H(\delta_R^{-1}T_R\psi)\|\|K\psi\|
  +\|K(\delta_R^{-1}T_R\psi)\|\|H\psi\|\ \gtrsim_\psi R^{5/2}.
\]
This follows immediately from (4) and Cauchy–Schwarz. The zero normalization is impossible outright.

For the **full domain** of smooth vectors with bounded \(\mathcal N\)-support, the opposite estimate is automatic for a suitable nonzero \(\psi\). Here smoothness means that the orbit map is \(C^\infty\) on every smooth finite-dimensional family of group elements. Families constant outside a compact parameter set suffice by precomposition locally with a smooth cutoff to a small ball about the parameter of interest.

1. Choose a nonzero smooth vector additionally supported where \(g,h\) are bounded at order \(s\), \(\bar q,\bar b\) at order \(r\), and \(\sup_R R^{r+1/2}\|P_R\bar b\|_2\) is bounded. For torus maps take the norms of their standard circle embeddings. The invariant bounds exhaust a full-measure set by section 3. Truncate first and smooth second using the auxiliary averaging of [MovingGauge](MovingGauge.md), section *What acts on the measured Hilbert space*. This yields such vectors densely. To check support, small auxiliary translations have orders \(s'\ge s+4,\ r'\ge r+4\) with \(s'\ge r'+5\). The new charts are bounded at the same orders, and the congruence factors and their inverses are bounded in \(H^{r+2}\). Multiplication by any \(H^{r+2}\) coefficient preserves the shell bound. Split its Fourier shifts at \(R/2\) as in section 3 and use the high-shift tail \(O(R^{-r-1/2})\) in \(\ell^1\). Each translate belongs to one common enlarged support subspace, closed in \(L^2\), hence so does the Bochner average. Norm convergence as the averaging balls shrink preserves nonvanishing for a sufficiently small ball.
2. All derivatives along each compact smooth group family of the transformed \(Y\) are bounded in \(H^{r+3}\) on such a support. Indeed they differentiate only the smooth outer functions composed with \(g\). The transformed \(\bar b\) and all parameter derivatives satisfy the same shell bound by the congruence formula and the product estimate in step 1. Derivatives of the new \(D\) inherit that bound since derivatives of \(dY\) lie in \(H^{r+2}\). Thus \(a_R,b_R\) and all their parameter derivatives are bounded uniformly in \(R\). The smooth rational function \(\Phi\) has derivatives bounded on bounded balls by its explicit formula. Derivatives of \(\chi\) are bounded too. Therefore the conjugated \(T_R\) and each fixed order of its derivatives cost \(O(\delta_R)\) as multipliers on the common enlarged support. For rigor use a support containing all \(U_l\psi\) in the family, then enlarge once more for all inverse transformations used to evaluate the conjugated multiplier. The next derivative bound justifies differentiation in restricted multiplier norm there. The orbit \(U_l\psi\) and its derivatives stay in the first closed support subspace. The product rule now proves the orbit derivative bounds for \(U_l T_R\psi\).
3. For \(v_j=2^jT_{4^j}\psi\) all these bounds are summable in \(j\). Every series \(Ja=\sum_j a_j v_j\) with **arbitrary bounded complex** coefficients lies in \(\mathcal D\), by smooth termwise differentiation on each plot and the common support before transport. The map \(J:\ell^\infty\to\mathscr H\) is bounded. The graph of \(HJ\) is closed by testing against all \(u\in\mathcal D\) and using \(\langle HJa,u\rangle=\langle Ja,Hu\rangle\). By the closed graph theorem \(HJ\) is bounded. In particular \(\|H(T_R\psi)\|=O(2^{-j})\), and similarly for \(K\).
4. The normal form on that pair tends to zero. Equation (4) forbids it. The argument uses only inclusion of this one family of series in the domain, even if the bracket equality is tested only on the individual \(T_R\psi,\psi\).

The contradiction survives time-dependent phases of implementing unitaries whenever the same spatial conjugation, derivatives and common test domain are retained. A limiting commutator of regularizations which fails to be the form of the limiting symmetric operators is a different notion.

## 6. What a nonvertical velocity can do

There are actual horizontal motions with the correct ADM **metric velocity**. Work in vacuum kinematics, fix a smooth vector field \(X\) and real constant \(\tau\), and prescribe
\[
 2K(q)=\mathcal L_X q+2\tau q.
\]
This gives \(K\in H^{r-1}\). With the convention \(\dot q=2NK\), use spatial motion \(NX\) and vertical compensation \(Y_N=\tau N I-(dN)X^\top\). The identity
\[
 \mathcal L_{NX}q +Y_N q+qY_N^\top=N(\mathcal L_Xq+2\tau q)
\]
is exact, including all spatial derivatives of the lapse. This is the infinitesimal conjugation action for the unitary semidirect flow with spatial data \(NX\) and vertical data \(-Y_N\). For instance, integrating \(u_t=N X\cdot\nabla u+(\tau N I)\,u\) on covector components with the additional zero-order term \(N(DX)^\top u\) gives pullback along the \(NX\) flow with a smooth invertible matrix factor by the ordinary matrix ODE along characteristics. Its tensor square has the stated action and stays positive. Equivalently use the one-parameter subgroup from the smooth spatial and matrix generators. The action on the recovered density is \(\delta_N L=\operatorname{div}(LNX)\). Choose \(N\) with a simple zero at a point where \(XN\ne0\). This moves \(L\) there for every sample.

This example fails the bracket already on transported labels. On \(Y=f\circ g\), the action is that of \(-NX\) on the outer function, and
\[
 [\delta_N,\delta_M]Y=((N XM-M XN) Xf)\circ g .
\]
At any given point choose a nonzero covector \(\lambda\) annihilating \(X\) there and a periodic lapse \(f(y)=\lambda((\sin(y_i-y_i^0))_i)\) realizing that differential at \(y^0\). For \(N=1,M=f\) the predicted commutator vanishes at that point whereas the structure shift on the label gives \(-q^{-1}(df,df)\ne0\), up to the overall convention. This comparison is on a material representative, with a fixed smooth background \(X\). Equation (4) supplies the invariant obstruction on the observed Hilbert space, even if the point labels themselves have no invariant marking. The example imposes neither the vacuum constraints on \(K\) nor the full ADM equation for \(\dot K\).

There is a useful test on domains smaller than the full smooth one. If action on \(T_R\psi\) is by a first variation plus \(T_R\) times the output on \(\psi\), the two rescaled differentiated blocks are
\[
 R^{r+1/2}P_R(\delta_N Y),\qquad R^{r-2}P_R(\delta_N D).
\]
If both go to zero and their norms and the gate derivative have a common \(L^2(|\psi|^2\mu)\) bound, the output on \(T_R\psi\) goes to zero. This holds for instance with corresponding moment bounds on \(H^{r+1/2}\) and \(H^{r-2}\) velocities. Thus two such actions cannot give (4) even there. The disk argument in section 5 removes **all** these velocity assumptions on the full smooth domain.

## 7. Scope and verification

* [Angular](HorizontalGaugeAngular.lean) and [Rigid](HorizontalGaugeRigid.lean) prove recovery up to a rigid motion from equality of angular tables on Euclidean lifts. [Material](HorizontalGaugeMaterial.lean) proves the chain rule for (1), the matrix identity for the leading jet, and the strictly positive squared coefficient. [Advection](HorizontalGaugeAdvection.lean) proves the Lie compensation, commutator and periodic separating lapse.
* [Shell](HorizontalGaugeShell.lean) proves the scaling, differentiation and tail implications. [Sample](HorizontalGaugeSample.lean) proves almost-sure convergence for all coefficients and the regularity of the blocks given the deterministic second-moment estimates, a pathwise operator bound, and the Sobolev remainder. Derivation of these estimates for the particular torus fields, the reconstruction and factorization through metric outcomes, and the nonlinear charts are the analytical steps above.
* [Probe](HorizontalGaugeProbe.lean), [Blocks](HorizontalGaugeBlocks.lean) and [Measure](HorizontalGaugeMeasure.lean) prove the smallness and positive limiting response, including the actual bounded operators on \(L^2(\mu)\). [Ward](HorizontalGaugeWard.lean) and [Shift](HorizontalGaugeShift.lean) derive the form identity and convergence from differentiated spatial conjugation and the classically convergent, dominated scalar rates. The realization by the concrete finite Fourier smearings is analytical.
* [Cost](HorizontalGaugeCost.lean) proves divergence of regulator vectors and the graph cost, [Form](HorizontalGaugeForm.lean) the velocity obstruction. [Disk](HorizontalGaugeDisk.lean), [Normal](HorizontalGaugeNormal.lean) and [Plots](HorizontalGaugePlots.lean) prove the Banach-space and smooth-series steps. The terminal theorem `ADM.MovingGauge.Horizontal.no_match` in [HorizontalGauge](HorizontalGauge.lean) combines the shell, transport and domain hypotheses. The plot bounds for the actual nonlinear group are proved in section 5 above. No Lean claim of an instantiated Sobolev measure or quantized normal is made.

The representation retains its position measurements, smooth affine momenta and fixed smooth spatial generators. The obstruction concerns the field-dependent shift **as the limit of the specified symmetric forms on the specified tests**. It neither excludes all quantizations of the structure function nor requires arbitrary kinematical probes to be physical observables. A smaller domain that omits the test family or lacks the bounded-coefficient series property needs its own analysis. A regulator that gives a different finite term in (4) changes the spatial prescription. The proof also uses the particular contrast of regularities in this measure class. It does not decide the case of a law with a different leading spectrum, a different state space or an independently reduced dynamics.

For comparison, [Torre and Varadarajan](https://arxiv.org/abs/hep-th/9811222) study implementability of finite changes of embedding for a free field on flat spacetime. The argument here concerns infinitesimal constraint forms on a positive metric position space and uses no Fock implementability criterion.
