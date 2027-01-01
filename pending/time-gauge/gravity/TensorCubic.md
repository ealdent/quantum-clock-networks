# Can the free tensor clock carry the first Einstein interaction?

At any two distinct finite readings, **no pair of vectors** in the calibrated free tensor Hilbert space satisfies the integrated first-order vacuum transition rule below. It is enough to ask for the components on a sequence of physical three-graviton states. The proof allows completely arbitrary initial coefficients. It never sums an instantaneous interaction Hamiltonian or assumes a state at intermediate times.

Import `TensorCubicInterval`. The namespace is `ADM.Quantum.HJ.TensorCubic`. Key results are `V_limit`, `born_iff`, `matrix_element`, `sharp_cost`, `no_selected`, `only_one` and `no_pair`. All norms below refer to the [translation-fixed free theory](DeSitterPhysical.md). This is a first variation about a specific free vacuum in a particular choice of canonical fields. No conclusion about a nonperturbative Hilbert space follows.

## Data and order of approximation

Use the flat compact slicing \(H=-c/4\ne0\), \(a(t)=e^{Ht}\), \(H^2=\Lambda/3\), \(z=i/(Ha)=-i\eta\). Both signs are allowed. The geometric volume and its signed branch calibrate the free clock. No spatially homogeneous fluctuation is included. Take trace-free transverse tensor coordinates \(\gamma\) with metric \(a^2 e^\gamma\), periods \(2\pi\), coordinate average per cell, unit lapse at the background and \(16\pi G=\hbar=1\). The input equations use the propagating tensor modes through cubic order.

* The [quadratic coefficient](LatticeTT.md) of the ADM symbol gives \(p^2/a^3+ak^2x^2/4\) per normalized real oscillator.
* The [spatial Einstein calculation](EinsteinVertex.md) uses actual positive metric curves, with seven evaluations of the integrated scalar curvature to extract a mixed third coefficient. The factor \(a\) and its sign in the action are fixed by that calculation.
* [The ADM kinetic calculation](EinsteinKinetic.md) proves the cancellation of all other cubic terms in `adm_limit`, allowing arbitrary controlled second- and third-order lapse and shift. [The constraint lift](LatticeLift.md) characterizes which finite first-order TT data admit simultaneous higher-order vacuum corrections. These checks address different issues. The first computes an action coefficient. The second addresses tangency to the nonlinear constraint surface.
* For the pure tensor interaction use the exponential parametrization in [Maldacena and Pimentel, equations (2.8)–(2.9)](https://arxiv.org/pdf/1104.2846#page=9) and [Maldacena, section 3.5](https://arxiv.org/pdf/astro-ph/0210603#page=18). There is no cubic tensor term with two time derivatives in these variables. This choice and the perturbative reduction matter for interpreting the calculation. The project uses its own spatial measure and overall action normalization. Neither a finite-cutoff operator ordering for the full constraints nor a proof of the quantum reduction is assumed to have been derived.

Write a formal bookkeeping parameter \(g\) in front of the cubic Hamiltonian. For three different real modes the term is \(-g\,a(t)Vxyw\). The coefficient \(V\) is the full mixed derivative, including all six permutations, with no further factorial. Every statement below about the correction concerns the coefficient of \(g\), with the zero-order state held fixed.


## The finite first variation

Let \(\psi_0\) be the product of the three normalized [regular-end](REGULAR-END.md) wavefunctions. Set
\[
 S=k_1+k_2+k_3,\qquad B=k_1k_2+k_2k_3+k_3k_1,\qquad C=k_1k_2k_3,\qquad
 L=C/S,\quad D=(B+L)/S .
\]
Here \(k_i>0\) are lengths. The letters \(D,L\) denote numbers in this section. The coordinate wave correction \(\psi_1=A(t)xyw\psi_0\) satisfies
\[
 (i\partial_t-\mathcal H_0)\psi_1=-aVxyw\psi_0
 \quad\Longleftrightarrow\quad
 A'+\frac{2(K_1+K_2+K_3)}{a^3}A=i a V ,
\]
where \(-i\partial_x\psi_0=K_1 x\psi_0\) and likewise for the other modes. `free_vacuum` and `born_iff` differentiate the real-time and real-position wavefunctions. Time differentiability of the product implies that of \(A\) by evaluation at \((1,1,1)\). This equivalence is for that separated ansatz.

The integrating factor and a primitive are
\[
 P(z)=\left(\prod_i(1+k_i z)\right)e^{-S z},\qquad
 J(z)=\left(z^{-1}+D+Lz\right)e^{-S z},\qquad J'(z)=-P(z)/z^2.
\]
The exponential in \(P\) occurs once, outside the product. `unique_end` proves uniqueness of this primitive on the real positive axis under decay at infinity. On the time path put
\[
 W(t)=-J(z(t))/H^2,\qquad G(t)=W(t)/P(z(t)),\qquad
 A(t)=VG(t)+d/P(z(t)),\quad d\in\mathbb C.
\]
`driven_iff` covers all solutions including the homogeneous freedom. \(P\) never vanishes on the path. The regular prescription sets \(d=0\). The exact derivative is \(W'=iaP\). `finite_limit` proves the boundary value of \(J/P-1/z\) is \(-(S-B/S-C/S^2)\) from the closed right half-plane. Thus the finite coefficient of \(G\) after subtracting \(ia/H\) is \((S-B/S-C/S^2)/H^2\). The finite boundary term does not control a sum at fixed nonzero \(z\).


## What the physical test asks for

For each triple of polarized sites \(p+q=r\) on distinct forward rays let \(\Omega_t\) be the transported vacuum and \(e_t\) the normalized circular excitation of charges \(+1,+1,-1\). It satisfies the [residual translation constraint](LatticeCharge.md). Both phases and both polarizations are available at each ray.

`V_limit` identifies the spatial mixed coefficient for waves with phases \(\alpha,\beta,\delta\) as \(a(t)V\sin(\alpha+\beta-\delta)\), where \(V\) is the all-cosine coefficient on that triple. `signs` and `forcing_eq` combine all eight quadratures in the fixed representation. If \(C,S\) here denote cosine and sine position operators, the source is
\[
 F_t=V(C C C-S S C+S C S+C S S)\Omega_t .
\]
[All three successive actions](DeSitterTriad.md) are in the operator domains. The individual actions occur in the ambient space. Their stated superposition is invariant. The source in the Hamiltonian comes with \(-a(t)\).

The phase of each one-quantum position amplitude is fixed by the prepared basis, including the free rotation. `channel_phase` gives \((-iH/k^{3/2})(1+kz)e^{-kz}\). Thus
\[
 \langle e_t,F_t\rangle = V M P(z(t)),\qquad
 M=i\sqrt2\,\prod_{j=1}^3(-iH/k_j^{3/2}),\qquad
 |M|^2=2H^6/C^3 .
\]
The factor \(\sqrt2\) includes the four surviving real terms. The opposite circular excitation has the opposite coefficient.


For initial and final first-order vectors \(\phi,\psi\) consider only the weak interaction-picture rule
\[
 \langle e_t,\psi\rangle-\langle e_s,\phi\rangle
  =\int_s^t i a(u)\langle e_u,F_u\rangle\,du
  =V M\,[W(t)-W(s)] .
\]
`project` checks the differential version on the separated first variation. `integrated` evaluates the integral with no ansatz for \(\phi,\psi\). The rule specifies only one component per triple. Counterterms whose projection there vanishes leave it unchanged. Different physical variables, vertices, domains and prescriptions for the initial state must be checked against this equation before applying the result.

## Why the rule has no pair of vectors

For \(n=1,2,\ldots\) choose the triangle with wavevectors \(n(3,0,0), n(0,4,0), n(3,4,0)\). The [polarization estimate](EinsteinVertex.md) supplies an actual basis triple with \(8V_n^2\ge (697n^2/100)^2\). Its indices may depend on \(n\). Supports at different \(n\) are distinct, giving an orthonormal sequence. The rest of the proof uses only this lower bound, so additional momentum channels cannot compensate the divergence.


Under a common dilation of the **frequencies** by \(n\), keep \(S,B,C,L,D\) for the undilated triple. \(D\) scales as \(n\), \(L\) as \(n^2\). The exponential has modulus one. `weight_limit` gives
\[
 \frac{|W_n(t)|}{n^2}\longrightarrow E(t)=\frac{L}{|H|^3 a(t)}.
\]
This number is positive and strictly distinguishes the times. `scaled_cost` is the identity
\[
 n\,|V_n M_n w|^2 =
 \frac{|V_n|^2}{n^4}\frac{2H^6}{C^3}\left(\frac{|w|}{n^2}\right)^2 .
\]
For the regular choice use \(w=W_n(t)\). For arbitrary initial data use \(w=W_n(t)-W_n(s)\). The reverse triangle inequality bounds its scaled magnitude below by a quantity tending to \(|E(t)-E(s)|>0\). Phase cancellations need no genericity or averaging assumption. The squared coefficients therefore dominate a positive multiple of the harmonic series eventually. Bessel's inequality forbids this for a vector or for a difference after free unitary transport.

`no_selected` excludes the regular first variation on even one slice. `only_one` bounds the number of representable slices for arbitrary componentwise data. `no_pair` and `no_trajectory` exclude the integrated and differential rules on any nondegenerate interval. The latter needs only differentiability of the individual tested matrix elements. Equivalently, one cannot differentiate a putative interacting family **in the free Hilbert norm** at zero coupling at both endpoints if the resulting derivatives must satisfy this rule.

[Smooth measurements](SWITCHED.md) give a norm limit and [timing information](TENSOR-TIMING.md) in this very same representation. The test does not exclude a finite cutoff, a change of representation, observables defined by time smearing or a nonanalytic dependence on coupling. Perturbative gravitational states also require solving gauge and dressing conditions. [Giddings and Perkins](https://arxiv.org/abs/2209.06836) discuss these issues on general backgrounds. This result uses the residual translations of a flat compact slice. It imposes no full de Sitter group constraint.
