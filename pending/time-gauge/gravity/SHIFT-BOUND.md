# What a correction to the spatial generator can change

The unit wave need not be invariant. Allow a different multiplication correction for **each** spatial direction. Assume a complex-linear functional \(\ell\) on the tests is positive on every test nonnegative on all positive smooth ADM configurations, and let \(J\) realize its squared norms. We use only the first coordinate circle and spatial fields \(h e_0\).

**Result.** On every test algebra containing the negative-weight labels, even the weak commutator at a single vector forces the expectation of \(I[w]\), \(w=1/\sqrt{\det q}\), to vanish. By [InverseNull](InverseNull.md), every word with a negative-weight insertion then becomes a null vector. The following two consequences are separate.

* No smooth-configuration probability law integrating the admitted polynomials can realize this commutator. Its expected \(I[w]\) is strictly positive.
* If the tests also contain an integrated positive reciprocal partner, such as \(I[v]\) or \(I[\sqrt v]\), the entire functional vanishes. This uses pointwise order and needs no representing law.

The [shear theorem](SHEAR.md) treats finite coordinate changes. This argument uses no finite symmetry, exponentiation, continuity of the generators in \(h\), or normal constraint. The tests here are polynomial and include arbitrary orders of spatial differentiation.

## Exact hypotheses

More generally let \(A\) be a strictly positive density with the project's convention \(\delta_h A=h\partial_0 A-r(\partial_0 h) A\), \(r\ne0\). Thus \(A=w\) has \(r=1\). Put \(M_f=I[fA]\) and \(F(f)=\operatorname{Re}\ell(M_f)\). We need every \(M_f\) and \(I[(\partial_0^m A)^2]\) for all integers \(m\ge0\). The integrated response is verified from the actual ADM shift by `hit_formula` in `ShiftModes` in the namespace `ADM.Quantum.ShiftBound`. Integration by parts gives
\[
 D_{h e_0} M_f=-i M_{\tau(f,h)},\qquad
 \tau(f,h)=-f'h-(1+r)fh'.
\]
Here \(D\) acts on the uncorrected wave. In a Hilbert realization use only
\[
 \langle d_h,J M_f\rangle-\langle J M_f,d_h\rangle
       =-i\ell(M_{\tau(f,h)})
\]
for the sine and cosine of each integer frequency, with \(d_h\) **any** finite-norm vector chosen once for each smooth \(h\). For instance \(d_h\) could be the action of the corrected generator on \(J1\). In `ShiftHilbert` the result follows directly from symmetry of any \(D_{h e_0}+M_{b_h}\) preserving the test space and the multiplication Gram law \(\langle Jp,Jq\rangle=\ell(\bar p q)\). The correction \(b_h\) may be complex, nonlocal within that algebra, and unrelated to the other corrections. The weaker matrix-element condition itself needs no Gram assumption beyond the squared norms.

## How the proof works

Cauchy–Schwarz bounds \(|F(\tau(f,h))|^2\) by \(4\|d_h\|^2\ell(M_f^2)\). For either trigonometric probe \(f_n\), repeated integration by parts and pointwise order give
\[
 n^{2m}\ell(M_{f_n}^2)\le\ell(I[(\partial_0^m A)^2]).
\]
Consequently there is one strictly increasing sequence \(n_j\ge2\) on which \(a_j^2\ell(M_{f_{n_j}}^2)\le1\) for both probes, where \(a_j=n_j^{2(j+1)+1}\). Take \(m=2(j+1)+2\) and then \(n_j\) large enough. This avoids any uniform bound on the growth of the derivative moments in \(m\).

For each of two phase choices form smooth profiles
\[
 h_b(x)=-\sum_j b_j a_j^{-1}\cos(n_j(x_0+c_j)),\qquad b\in\ell^\infty(\mathbb N,\mathbb R).
\]
Both \(h_b\) and its first derivative have supremum at most \(2\|b\|_\infty\). Positivity of \(F\) implies \(|F(u)|\le F(1)\|u\|_\infty\). Thus for each fixed \(j\) the functional \(b\mapsto a_j F(\tau(f_{n_j},h_b))\) is continuous. For each fixed \(b\) the commutator bound makes this family bounded in \(j\), even if \(\|d_{h_b}\|\) is uncontrolled as \(b\) varies. Banach–Steinhaus gives a uniform bound on its operator norms. Test on the \(j\)-th coordinate vector, once with \(c_j=0\) and once with \(c_j=\pi/(2n_j)\).

The two responses \(F(\tau(\sin n_j x_0,\cos n_j x_0))\) and \(F(\tau(\cos n_j x_0,\sin n_j x_0))\) must both remain bounded. Their difference is precisely \(n_j rF(1)\). Hence \(\ell(I[A])=0\). The proof uses no invariance of \(F\).

## Boundary of the result

`weak_iff` in `ShiftConsequences` proves the converse for the specified inverse-density probes alone. Once \(I[w]\) is null, their matrix elements admit the zero response. This is much weaker than implementing the full spatial group. `no_smooth_correction`, `full_volume` and `half_geometry` give the exclusions above. A Hilbert norm on physical amplitudes after quotienting the tests need not be a multiplication Gram on the original algebra.
