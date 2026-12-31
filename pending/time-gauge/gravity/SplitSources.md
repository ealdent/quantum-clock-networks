# Continuum constraint brackets and the domain of a local lapse

**Finding, 31 December 2026.** In the primary texts checked, I found neither a construction of the unreduced Lorentzian \(3+1\) algebra with common Hilbert-vector actions satisfying the [plan](PLAN.md) nor an external impossibility theorem with the hypotheses of [LapsePair](LapsePair.md). There are nonzero off-shell commutators in closely related theories. The crucial question is **what is being composed**. Taking all matrix elements on one test space does not guarantee that either constraint maps those tests into the Hilbert space. No physical inner product or choice of time follows from the bracket alone.

The comparison asks for arbitrary local advances and spatial shifts before solving the constraints, with \(q^{-1}(l\,dm-m\,dl)\) varying under subsequent operations. A matter field used in a change of variables need not be a deparametrizing clock. I have not counted reduction with a clock, a single master constraint, or vanishing on invariant states as verification of this bracket.

## What would have to transfer

Use the normalized torus mean \(M\), \(v=\sqrt{\det q}\), \(A_p=M(p/(1+v))\), its multiplier \(F_p\), and \(V_l(p)=[H_l,F_p]\psi\). In the smooth positive-metric realization, the following tests at one nonzero state force \(l\,dm-m\,dl=0\) pointwise. This allows different proportionality constants on disconnected patches.

* **Domain and contact.** \(H_l\psi\) and \(H_l F_p\psi\) are Hilbert vectors for every smooth real \(p\). The same coefficient \(\kappa\) must work for both lapses. In the real pairing the diagonal test is
  \[
  -2\operatorname{Re}\langle V_l(p),F_p\psi\rangle
    =\frac{3\kappa}{4}\int M\!\left(lp^2\frac{v}{(1+v)^4}\right)\|\psi(z)\|^2\,d\mu(z),
  \qquad \kappa\ne0.
  \]
  [LapseOne](LapseOne.md) separately uses symmetry and a polynomial table with represented first rows to exclude smooth positive samples at one nonzero lapse. The pair argument needs no such full table.
* **Matching.** \(mp=lr\) implies \(V_m(p)=V_l(r)\) as vectors. A diagonal contact alone misses an imaginary current or a component outside the tested cyclic space. See [LapseShell](LapseShell.md) for the extra reality and totality argument.
* **Spatial order.** The real skew pairing of \(H_lF_p\psi,H_mF_r\psi\) with the lapses interchanged must give the antisymmetrized first spatial variation. The contradiction already uses a uniform bound at bounded \(\|p\|_\infty,\|r\|_\infty\), with no derivative cost ([OrderZero](LapsePairUniform.lean), [parallel](LapsePairParallel.lean)). The state-weighted first moment of the spatial \(L^2\) current is sufficient in [metric](LapsePairMetric.lean). A first derivative on a vertex label does not establish this estimate.

No \(H_lH_m\psi\) is required. In particular, weak convergence of inserted outputs at a cutoff would leave the skew pairing of their weakly null remainders uncontrolled. Strong convergence of the first outputs would suffice to pass this pairing to the limit. [GraphKinematics ``3–7](GraphKinematics.md) shows why roughness alone is insufficient. Its \(C^{2,1}\) model has contact, matching and spatial covariance, yet the two-normal identity fails even on ordinary smeared volume. The curvature domain of a second normal action on the constant remains a separate question. The algebraic [Lorentzian test space](LORENTZIAN.md) also has to be distinguished from a positive Hilbert representation.

## What the primary papers establish

**The closest calculation with all the brackets as forms.** Thiemann [1] takes finite linear combinations of occupation states, defines a matrix-element limit for each Wick polynomial, and computes the constraint brackets for **Euclidean** vacuum gravity in \(3+1\), using a real connection, white-noise covariance and a density-two Hamiltonian. Proposition 3.2 permits a choice of order of cutoff removal **for each grouped term** in (3.73). The result (3.74) is the normal-ordered classical bracket. Equations (3.77)–(3.78) show how changing the order can give a divergence. The successful prescription can set \(\Lambda_{\rm reg}=0\), while (3.206), (3.209)–(3.210) and the remarks allow a regulator-dependent addition \(\Lambda_{\rm reg}\delta^{ab}\) to \(E^a_iE^b_i\). This is distinct from a cosmological constant. Neither an order-independent product nor Hilbert vectors for the capped volume insertions follow. Equation (2.13) gives a polynomial starting point for **Lorentzian** ADM. The paper leaves the corresponding commutators open.

**The 2026 update.** Thiemann [5] constructs background-independent Fock variables using suitable matter and geometry as scalar half-densities. Gauss and spatial generators preserve a common test space. Equations (5.1)–(5.5) give their algebra and covariance of the normal-ordered Hamiltonian form. Immediately after (5.5) the author explicitly defers \([C[N],C[N']]\), including the question of additional terms from restoring normal order. A dense form domain supplies no proof of the first rows, matching or spatial bound above. The use of matter is not the decisive gap.

**Nondegeneracy and non-Abelian loops.** Thiemann [3] treats nondegenerate \(3+1\) data in a finite-resolution coherent-state estimate. Equations (4.13)–(4.16) are conditional on subleading corrections. The explicit density-one calculation in `5 concerns **\(1+1\) parametrized field theory**. Equations (5.23), (5.28), (5.35), (5.41) act on differentiable dual coefficients with nonzero geometry. The last bracket includes inverse-density factors, a normal-constraint term already present in the classical (5.6), and extensions from normal ordering the matter sector. Sections 5.6–5.7 contrast degenerate step labels and leave the physical solutions open. A nonzero volume expectation in cells does not prove a pointwise positive ADM multiplication law.

Varadarajan [4] gives a genuinely nonzero Euclidean \(SU(2)\) comparison with a separately quantized right side, (5.72). The constraint has weight \(4/3\), the lapse weight \(-1/3\). A displaced vertex retains nonzero volume under the Rovelli–Smolin prescription, so the second action samples a changed lapse. The states are functionals on spin networks, with a regulating metric label without conformal symmetries. Sections 7.5–7.7 restrict the allowed families of bras and distinguish the space for one action from the subspace for a pair. Section 6 checks **finite** spatial covariance. Section 8 discusses choices for special vertices and semianalyticity. The Lorentzian extension remains prospective on p. 89. This construction supplies neither a Hilbert scalar product for the required cross pairing nor the ADM multiplier tests. Its regulating metric label cannot simply be read as the dynamical inverse metric in that pairing.

**An obstruction for an invariant vector.** Lewandowski and Marolf [7, Appendix A] prove that on compact space a unitary diffeomorphism action, a covariant family \(H(N)\) linear in scalar lapses, and a **diffeomorphism-invariant Hilbert vector** in every domain imply \(H(N)\psi=0\) for all \(N\). Locally a coordinate function \(M\) and \(M+tN\) differ by a diffeomorphism for small \(t\). Constancy of \(\|(H(M)+tH(N))\psi\|^2\) kills its quadratic coefficient. No contact or matching enters. This cannot be applied to a general off-shell vector. In particular the graph model transports the constant by a square-root likelihood. Separately, `III.C proves zero commutator for the specified loop-attachment operators on vertex-smooth distributions. Their same-vertex term sees only the symmetric product of lapse values. This explains the importance of displacement in [4].

**Two actual changes of domain.** In \(1+1\) polymer parametrized field theory, Laddha and Varadarajan [2] find both sides trivial at weight one on the Lewandowski–Marolf distribution space. The weight-two Hamiltonian on that same space is ill-defined. Separately smooth functions of the two chiral vertex lists give a stable distribution space and a nontrivial anti-representation, (125)–(133). The density-two algebra there has vector-field smearings and no independent inverse-metric structure function. In \(3+1\) Euclidean \(U(1)^3\), Thiemann [6] uses constraints linear in the connection. Definition 3.2 compares mixed derivatives of **labels and phases**. The unitaries are weakly discontinuous. Infinitesimal derivatives in (4.4)–(4.5) act on smooth dual coefficients. A first-order derivation has zero double commutator with multiplication, so it cannot supply the specified nonzero contact. I did not verify global existence and preservation of nondegeneracy for every label flow. Rodriguez Zarate and Thiemann [8, `2] distinguish this finite version from the separate Fock form prescription (2.20). Neither supplies the missing Hilbert vectors.

## Separating the curvature gradients

The following construction is our calculation. The [Lean result](SplitGravity.lean) covers the three pairwise form brackets and further linear probes. The [domain analysis](SplitWickDomain.md) is partial. This distinction matters because matrix elements can converge while a column has no Hilbert representative.

Use vacuum ADM on the normalized \(2\pi\)-torus, \(\hbar=1\), \(\Delta=\det q\). Multiply the ordinary normal density by \(v^5\) as in [1, (2.12)–(2.13)]. For lapse density \(f\) of weight \(-5\) use
\[
 C_f=\int f(K+U),\qquad
 K=\Delta^2\left(\operatorname{tr}(qPqP)-\tfrac12(\operatorname{tr}(qP))^2\right),
 \qquad U=-\Delta^3 R(q),\qquad
 D_X=\int P^{ij}(\mathcal L_Xq)_{ij}.
\]
Expand \(U\) with cofactors **before** discretization. Every monomial has either one second derivative or two first derivatives of \(q\), with all other factors undifferentiated. No inverse remains. On positive \(q\), the [ADM brackets](ADM-notes.md) and [density rule](HalfLapse.md) give
\[
 \{C_f,C_g\}=D_{\beta(q)},\quad
 \beta(q)=\Delta^4\operatorname{adj}(q)(f\,dg-g\,df),\quad
 \{D_X,C_f\}=C_{X(f)-5f\operatorname{div}X},\quad
 \{D_X,D_Y\}=D_{[X,Y]} .
\]
Indeed the two derivatives of the common lapse factor cancel in the wedge, and the extra variations of \(v^5\) are ultralocal and symmetric in \(f,g\). These are polynomial identities after expansion, extending from the open positive cone. The right side is Wick ordered **as one polynomial**, including spatial derivatives of \(\beta(q)\).

### One cutoff for all three pairs

Take nine canonical components and apply the orthogonal projection onto symmetric matrices in both fields. This leaves three antisymmetric components uncoupled. Use real Hartley modes and the usual finite span of occupation vectors \(\mathcal E\) in bosonic Fock space. Per mode put \(Q=(a+a^\dagger)/\sqrt2\), \(P=(a-a^\dagger)/(i\sqrt2)\). For odd \(n\ge21\) retain the full Fourier cube \(|k_j|\le(n-1)/2\) and evaluate on the \(n^3\) periodic grid of step \(h=2\pi/n\). Discrete Fourier orthogonality gives \([Q_x^A,P_y^B]=i n^3\delta^{AB}\delta_{xy}\). Every vacuum two-point contraction also vanishes at distinct sites. Weight grid sums by \(n^{-3}\) and Wick order each entire polynomial.

1. Keep \(K_x\) at one site. In \(U_y\) use centered differences \(d_i^{(r)}Q_y=(Q_{y+rh e_i}-Q_{y-rh e_i})/(2rh)\). For a product of first derivatives use radii 1 and 2, one per factor, even for equal directions. Use \(d_i^{(1)}d_j^{(1)}Q_y\) for a second derivative. Each monomial is at most linear in the field at any one site \(x\ne y\).
2. In \(D_X\) keep \(P,X,\partial X\) at \(x\), but take \(Q\) and its radius-one differences about \(x+8h e_1\). The two field sites in every resulting shift monomial are at least seven steps apart. Each normal monomial has diameter at most four. The fixed direction is a regulator choice.

**Why the pair calculation simplifies.** For \(C,C\), the equal-center contribution cancels in \(f_xg_y-g_xf_y\). The \(K,K\) and \(U,U\) commutators vanish separately. Off center only one field in \(U_y\) can contract with \(K_x\). For \(D,C\) the two sites in a shift cannot both meet a single normal monomial. For \(D,D\) the possible double contractions of \(PQ\) with \(PQ\) are real and identical in the two orders. Thus the Wick expansion leaves exactly the single contraction in each commutator. Writing \(W_n\) for quantization and \(\{Q_x^A,P_y^B\}_n=n^3\delta^{AB}\delta_{xy}\), the finite identity on \(\mathcal E\) is
\[
 [W_n(F_n),W_n(G_n)]=i W_n(\{F_n,G_n\}_n).
\]
This is an identity with the **lattice Poisson bracket**. Closure on the continuum structure function still requires a limit.

The separation matters. In one component at one site let \(b=n^3\). From \([Q,P]=ib\) and \(W_n(Q^2)=Q^2-b/2\) one gets
\[
 [W_n(PQ),W_n(Q^2)]=-2ib\,W_n(Q^2)-ib^2.
\]
Moving the first \(Q\) to a neighboring site removes the last term while leaving the same continuum single-form symbol. This is a regulator sensitivity check, not a claim of uniqueness.

**Limit and checks.** Between two fixed vectors of \(\mathcal E\), normal ordering leaves only finitely many external Fourier modes. Equivalently, extract coefficients of the classical polynomial on two independent finite-mode creation and annihilation labels. The scaled grid gradients \(n^3\partial F_n/\partial Q_x^A\) and their momentum analogues converge on those labels to Euler derivatives. Move differences by periodic summation by parts and translations by inverse translation. All remaining factors are samples of smooth functions converging with every fixed derivative, since each difference is an average of a derivative and \(8h\to0\). The grid sum then converges to the integral. Polynomial degrees are uniformly bounded, so finite interpolation passes this convergence to each coefficient. For arbitrary fixed smooth smearings, write \(W(F)\) for the resulting single form on \(\mathcal E\times\mathcal E\). The checked conclusion for every \(u,w\in\mathcal E\) is
\[
 \lim_{n\to\infty}\langle u,[W_n(F_n),W_n(G_n)]w\rangle
     =i\,W(\{F,G\})(u,w).
\]

* Set \(q=cI\), \(P^{11}=\sin x_1\) alone, \(f=1\), \(g=\sin x_1\). The shift is \(c^{14}\cos x_1\,e_1\) and \(D_\beta=-c^{15}\). Commuting the bracket with a constant trace momentum tests the derivative \(-15\) of the real symbol, versus \(-1\) with the shift frozen. A linear momentum allows only a single contraction.
* **Vacuum obstruction on paper.** Project the degree-ten creation part of the form column \(W(C_1)(\,\cdot\,,\Omega)\) onto the trace polarization. There \(Q^+=u I,\ P^+=iu I\), and \(K^+=3u^{10}/2\). The curvature has degree eight. For each positive integer \(k\), take eight constant quanta and two in the normalized cosine \(\sqrt2\cos(kx_1)\), all in this polarization. Their matrix element is the same nonzero constant because the mean square of that cosine is one. These vectors are orthonormal, so Bessel's inequality excludes a Hilbert output even for the vacuum.

**What remains.** Linear probes are covered by `W.metric_response`. A third normal constraint or a shift can create multiple contractions. Its agreement with a separately discretized right hand side is open. There is no positive pointwise metric law, division back to density one, invariant continuum operator domain, or physical solution here. In particular the limit of regulated commutators cannot be substituted for the skew product of first Hilbert rows assumed in the two-lapse proof.

## Primary texts and verification limits

Numbering is local to this note. Links and equation numbers refer to the arXiv PDFs. Consensus search and record fetch were used for discovery. The Consensus record with the title of [5] carries an abstract matching the [short companion](https://arxiv.org/pdf/2606.24858#page=1). The statements above use the long paper directly. I checked the cited passages, without independently reproducing the published regulator estimates or the full graph construction. This was a targeted search, with no priority claim.

1. T. Thiemann, [*Non-perturbative Quantum Gravity in Fock representations*](https://arxiv.org/pdf/2405.01212#page=7) (2024), (2.12)–(2.13), [`3.3, (3.40)–(3.48)](https://arxiv.org/pdf/2405.01212#page=17), [Propositions 3.1–3.2](https://arxiv.org/pdf/2405.01212#page=21), [cutoff dependence](https://arxiv.org/pdf/2405.01212#page=25), [Corollary 3.1 and remarks 0–8](https://arxiv.org/pdf/2405.01212#page=49).
2. A. Laddha and M. Varadarajan, [*The Hamiltonian constraint in Polymer Parametrized field theory*](https://arxiv.org/pdf/1011.2463#page=37) (2010 preprint), ``7.2–7.3 and [``8.1–8.4](https://arxiv.org/pdf/1011.2463#page=44), especially (131)–(133).
3. T. Thiemann, [*Non-degenerate metrics, hypersurface deformation algebra, non-anomalous representations and density weights in quantum gravity*](https://arxiv.org/pdf/2207.08299#page=16) (2022 preprint), `4 and [``5.4–5.7](https://arxiv.org/pdf/2207.08299#page=21), especially [(5.41) and its interpretation](https://arxiv.org/pdf/2207.08299#page=22).
4. M. Varadarajan, [*Anomaly free quantum dynamics for Euclidean LQG*](https://arxiv.org/pdf/2205.10779#page=5) (2022), (2.4), [``5–6, (5.72)](https://arxiv.org/pdf/2205.10779#page=59), [`7.5, p. 79](https://arxiv.org/pdf/2205.10779#page=79), [`8(ii)–(iii)](https://arxiv.org/pdf/2205.10779#page=83), [`9, p. 89](https://arxiv.org/pdf/2205.10779#page=89).
5. T. Thiemann, [*Non-perturbative, background independent canonical quantum gravity in Fock representations*](https://arxiv.org/pdf/2606.28788#page=5) (2026), ``2–4, [`5, pp. 26–27](https://arxiv.org/pdf/2606.28788#page=26) and [p. 37](https://arxiv.org/pdf/2606.28788#page=37).
6. T. Thiemann, [*Exact quantisation of \(U(1)^3\) quantum gravity via exponentiation of the hypersurface deformation algebroid*](https://arxiv.org/pdf/2207.08302#page=9) (2022 preprint), Theorem 3.3, [Definition 3.2, (3.51)–(3.52)](https://arxiv.org/pdf/2207.08302#page=11), [`4, (4.4)–(4.5)](https://arxiv.org/pdf/2207.08302#page=14).
7. J. Lewandowski and D. Marolf, [*Loop constraints: A habitat and their algebra*](https://arxiv.org/pdf/gr-qc/9710016#page=10) (1997 preprint), `III.C, (3.12)–(3.15), [Appendix A, pp. 27–28](https://arxiv.org/pdf/gr-qc/9710016#page=27).
8. A. M. Rodriguez Zarate and T. Thiemann, [*Hamiltonian renormalisation IX. \(U(1)^3\) quantum gravity*](https://arxiv.org/pdf/2505.13037#page=4) (2025), `2, (2.13)–(2.14) and [(2.18)–(2.20)](https://arxiv.org/pdf/2505.13037#page=6).
