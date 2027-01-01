# Reading the same gravitational radiation on different slices

Consider two observers who integrate the electric and magnetic Weyl components on different smooth spacelike surfaces in a marked de Sitter universe. Can each recover the other's observable? Can a local pair of such measurements influence one another across a spacelike slice? These questions have distinct answers about information and support.

* **Global recovery.** Every smooth real tensor test on either graph has a smooth real test on the other giving the same operator on the common finite-particle core and the same unitary pulse at every strength. The transfer may use the entire second graph.
* **Local commutation.** On a single graph, disjoint closed supports give commuting fields and commuting pulses. For measurements on two graphs there is a sufficient criterion using a third spacelike graph through both regions.
* **What can be recovered.** The extracted real coefficients are precisely the rapidly decreasing sequences on the two signed polarizations and two quadratures. Redundant tests are identified exactly. The action on the vacuum determines this equivalence relation.

The formal entry point is [SliceFluxTetrad](SliceFluxTetrad.lean) in `ADM.Slice.GraphFlux`. These are statements about the **linearized vacuum gravitational field**. The measurement operators use both radiative polarizations, all nonzero integer momenta and the entire radiative Fock space. No test-frequency cutoff, occupation ceiling, small graph displacement or independent matter clock occurs in these statements.

## What the observer integrates

Use a three-torus of period \(2\pi\), normalized marked coordinate measure and the orthonormal frame of the homogeneous background. Take \(H=-c/4\), \(a(t)=e^{Ht}\) and \(\eta(t)=-1/(Ha(t))\) for \(H\ne0\). For \(H=0\) use \(\eta=t\).
With a smooth periodic proper-time function \(\tau(x)\), let \(T=\eta\circ\tau\). The spacelike condition is exactly
\[
 |\nabla T|^2<1 \quad\Longleftrightarrow\quad
 |\nabla\tau|^2<a(\tau)^2.
\]
The equivalence follows from \(d\eta/dt=1/a\) in `proper_spacelike`. In the expanding or contracting patch, a conformal graph \(T\) must lie in the range of \(\eta\) for this physical reading. The conformal field identities also make sense on the rest of the flat conformal cylinder.

For \(m=(p,d)\), \(p\ne0\), \(d\in\{0,1\}\), write \(\omega=|p|\), \(J_p v=p\times v\) acting on each column and \(A_m=(P_m,J_pP_m/\omega)\) with \(P_m:P_m=2\). At one event a **single signed creation coefficient** of the two tensors is
\[
  \frac{\sqrt{\hbar}}{2a(\tau)^3}\sqrt{\omega^3/2}
       A_m e^{i(\omega T(x)-p\cdot x)} .
\]
`curvature_identity` follows [the metric calculation](SliceWeylMode.md) through `signed_read`, including the magnetic sign and the extra \(a^{-2}\) of the tetrad. `smeared` identifies the creation vector of `detector` component by component with the actual iterated coordinate integral against any smooth real weight. It does not require a point field operator. These are background components at the graph events. An observer using the graph normal would also have to transform the tetrad. A smooth spatial volume factor can be included in the weight.

## Why bending the slice does not mix the readings

For pairs \(F=(E,B)\) use the ordinary sum of both tensor contractions and put
\[
 K(v)F=(-J_v B,J_v E),\qquad M_T=I-K(\nabla T),\qquad
 Q_T(F,G)=\operatorname{avg}((M_TF)\cdot G).
\]
Labels \(i=(m,b)\) select the cosine and sine, respectively, of \(\theta_m=\omega T-p\cdot x\). Denote the resulting real tensors by \(W_i(T)\), with the common frequency weight and tetrad factor removed. [Polarization](SliceFluxPolarization.lean) gives \(K(p)A_m=\omega A_m\). For \(A_m,A_n\) let \(d=A_m\cdot A_n\), \(V_j=K(e_j)A_m\cdot A_n\). Then \(p\cdot V=\omega_m d\) and \(q\cdot V=\omega_n d\). In each of the sum and difference phases this makes the tilted integrand a periodic divergence when the corresponding sum or difference of frequencies is nonzero. At zero frequency difference the polynomial phase is spatial, and integration by parts kills the slope correction. Ordinary torus orthogonality gives the answer, including equal and antipodal momenta and polarization degeneracies. The result [`wave_flux`](SliceFluxQuadrature.lean) is
\[
 Q_T(W_i,W_j)=2\,\delta_{ij}.
\]
This identity alone permits any smooth periodic \(T\). Positivity and a nonsingular change of detector require more.

For \(v=\nabla T\), the density on the diagonal is
\[
 |B-J_v E|^2 +(1-|v|^2)|E|^2 + |v^\top E|^2.
\]
This holds for arbitrary smooth pairs of rank-two tensors, including nonphysical test components. The cubic identity \(K(v)^3=|v|^2 K(v)\) gives
\[
 M_T^{-1}=I+\frac{K(v)+K(v)^2}{1-|v|^2}.
\]
To use an ordinary test \(G\) at proper time \(\tau\), form \(F=M_T^{-1}[\sqrt{\hbar}\,G/(2a(\tau)^3)]\). The inverse conversion `dial` works for positive \(\hbar\). Both conversions preserve support. These are pointwise operations. Changing the entire time graph is different.

## The high-frequency test

Write \(c_i(F)=Q_T(F,W_i)/2\). Merely proving Bessel's bound \(2\sum_i c_i^2\le Q_T(F,F)\) would leave the vacuum variance uncontrolled. The graph admits a local spatial differential operator
\[
 D_T F=-M_T^{-1}\sum_j \partial_j(K(e_j)F).
\]
Integration by parts on the graph gives
\[
 c_{m,0}(D_T F)=\omega c_{m,1}(F),\qquad
 c_{m,1}(D_T F)=-\omega c_{m,0}(F).
\]
The phase derivative produces both the spatial momentum and the slope term in \(M_T\). See [`gradient_wave`](SliceFluxTransport.lean) and [`evolve_flux`](SliceFluxEvolution.lean). Thus the second iterate acts on the coefficients by \(-\omega^2\).

Iterate, apply Bessel again and use \(\sum_{p\ne0}|p|^{-4}<\infty\). [`extracted`](SliceFluxRapid.lean) gives \(\sum_i\omega_i^n |c_i|<\infty\) for every natural \(n\). Conversely every such sequence \(a_i\) gives
\[
  B_T a=\sum_i a_i W_i(T),\quad
  c_i(B_T a)=a_i,\quad Q_T(B_T a,B_T b)=2\sum_i a_i b_i.
\]
The series defines a smooth function of spacetime **before** restriction. The proof bounds every derivative of the summands and justifies taking the mean term by term. It avoids postulating completeness of the TT waves on unconstrained data. See [`spacetime`](SliceFluxSpacetime.lean), [`range_iff`](SliceFluxRange.lean) and [`conserved`](SliceFluxMove.lean).

## Exact quantum comparison

The complex creation coefficient is
\(z_m=2\sqrt{\omega_m^3/2}(c_{m,0}+i c_{m,1})\).
It is square summable. The zero momentum slots are removed explicitly. `observable` is the symmetric operator on the common finite-particle core and `pulse` is its [unitary exponential](SliceWeylPulse.md) with positive sign in the exponent. To transfer the reading to \(U\), use \(B_U c(F)\). The extracted coefficients, the operator and its pulses are unchanged. Transfer through an intermediate graph gives exactly the same representative. Returning to the starting graph projects to the radiative representative. `from_ground` and `pulse_iff` give the converse by reading vacuum-to-one-particle coefficients and differentiating the pulses at zero. `array_transfer` includes both physical scale conversions.

## Why local commutation survives

Define \(J(a_0,a_1)=(-a_1,a_0)\) separately for each signed polarization, and
\[
 R_{T\to U}F=B_U(\omega^3 Jc(F)).
\]
[`commutator`](SliceFluxQuantum.lean) gives
\([Y_T(F),Y_U(G)]=2i Q_U(R_{T\to U} F,G)I\).
Exchanging the two tests negates the real response. The corresponding pulse exchange phase is the exponential of the commutator coefficient times minus the product of strengths. This uses the actual Fock representation.

1. On a horizontal graph \(R_{s\to s}(E,B)=(D B,-D E)\), for a **local third-order differential operator** \(D\). [The polarization sum](SliceFluxFlat.md) and three integrations by parts remove the nonlocal TT projection. A homogeneous test gives zero.
2. If two graphs agree near every nonzero entry of a radiative field on the first, its energy density agrees there. On the remainder the change is nonnegative. The integrals agree by `conserved`. Faithfulness of the mean and strict positivity force the change to vanish everywhere, so a zero patch stays empty. This is [`SameOn.propagate`](SliceFluxPropagation.lean).
3. To test the response at a point \(x\) off the source support, [flatten a small patch](SliceFluxPatch.md) around \(x\) without disturbing the source. On the horizontal slice through \(x\), test the response with its own value as a smooth field times a squared bump supported strictly inside this patch. Reverse the source and detector by reciprocity. The horizontal impulse vanishes off the bump support. Step 2 carries this support statement to the flattened graph, which agrees with the original one at the source.
   The reversed pairing vanishes. Positivity of the squared-bump test forces zero response at \(x\). This proves [`causal`](SliceFluxLocality.lean).
4. For two different graphs, `Separates T F U G V` requires a smooth spacelike \(V\) equal to \(T\) near the closed support of \(F\), meeting \(U\) wherever \(G\ne0\), with \(F\) vanishing locally there. `graph_local` then applies the same energy argument and proves exact operator and pulse commutation. We do not assert that this witness exists for every pair of regions described as spacelike in other coordinates.

## Scope and earlier work

[Anco and Pohjanpelto](https://arxiv.org/abs/math-ph/0202019) classified local currents of free massless spin fields, with a [discussion of the graviton case](https://arxiv.org/abs/math-ph/0306072). [Higuchi](https://arxiv.org/abs/1204.1684) studied Weyl and gauge-invariant graviton correlators in Minkowski and de Sitter settings. The statements here use explicit signed torus modes and prove exact real test-function reconstruction with the periodic zero sector removed.

[Torre and Varadarajan](https://arxiv.org/abs/hep-th/9811222) found an obstruction to implementing generic surface changes for free Klein–Gordon fields in a fixed Fock representation. [Agulló and Ashtekar](https://arxiv.org/abs/1503.03407) discuss a generalized unitarity criterion. In this calculation the test itself changes with the graph. There is no asserted unitary implementing the identification that keeps the same coordinate Cauchy data on every graph.

A single field can carry spatial momentum. [Neutrality](SliceWeylLocal.md) and the cost of a gravitational reference still matter. Exact graph commutation here does not imply exact local commutators of finite-resource [chart instruments](TorusCanonicalCausal.md). In particular, \(T\) labels a surface in a specified geometry. Treating its label as a measured quantum clock would assume the identification that the clock experiment must establish. Neither volume shear nor dynamical perturbations of the light cone were included in the radiative reconstruction.
