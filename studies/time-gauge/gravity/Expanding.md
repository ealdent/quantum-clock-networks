# A clock from the large volume branch with positive cosmological constant

**Result.** For the mixed Hessian ordering of [Lorentzian gravity](LORENTZIAN.md), three explicitly determined factors turn the entire normalized Hamiltonian constraint into a convergent family of operators in a precise pointwise sense. The clock variable is a field. Its leading normal velocity comes from the momentum of the gravitational volume phase. Different advance profiles commute only in the limit. At every finite scale their commutator still measures the inverse metric.

Continue with the [conditional equation](ExpandingProfile.md) and the [relational measurement](ExpandingTest.md). The Lean namespace is `ADM.Quantum.Response`.

## The factors and the threshold

Use the smooth torus, normalized integral \(I\), and real potential of [RESPONSE](RESPONSE.md). Set \(v=\sqrt{\det q}\), \(\sigma=\sqrt v\), \(h=\sigma\phi\). Let
\[
 V=I[v],\qquad \mathcal R=I[v\,R(q)],\qquad B=I[v\phi^2].
\]
For \(\Lambda>0\) take \(c^2=16\Lambda/3,\ ac=-4,\ \lambda=-3c/8\).
The expanding branch has \(c<0\), and \(H=-c/4\) gives \(\lambda=3H/2\).
Define
\[
 F=icV+ia\mathcal R + zB,\qquad z=-(m+i\lambda)/2,\qquad
 \kappa=m^2+\lambda^2.
\]
Here \(\kappa=u''(0)\) is the scalar mass squared, while \(m\) is the shifted frequency. The large terms from \(\Lambda\) and from \(R(q)\) cancel by the first two equations for \(c,a\). Conjugation by the scalar factor then leaves the multiplier coefficient
\[
 \kappa/2+3icz/4-2z^2 .
\]
[ExpandingRoot](ExpandingRoot.lean) proves that a root with negative real part exists **iff** \(\kappa>3\Lambda/4\). It is the displayed root with \(m>0\). At and below threshold this Gaussian construction has no damping. This is a statement about this ansatz, with no exclusion of other states.

The shift and the integrated phases have established antecedents. In Hubble units \(H=1\) the threshold is \(9/4\). Compare Chakraborty et al., [The Hilbert space of de Sitter quantum gravity, equations 3.49–3.52](https://arxiv.org/pdf/2303.16315#page=16). On the expanding branch \(z=-i\Delta/2\) for \(\Delta=3/2-i m\) in those units. The authors qualify the mass relation by ordering and classical limit assumptions. Their state space and inner product do not follow here. This calculation fixes its own ordering, works with arbitrary nonconstant metrics on \(T^3\) and proves an operator identity on a specified domain.

## Meaning of multiplication by an exponential

Only polynomials of smooth local integrals are in the original domain. For a normal, shift or any operator with vanishing triple commutators against local multipliers, the algebraic transformation by \(e^{zI[f]}\) is
\[
 A\longmapsto A + z[A,M_f]+(z^2/2)[[A,M_f],M_f].
\]
Composition of the three transformations is `frame`. On the common polynomial core take \(E_k(F)=\sum_{j=0}^k F^j/j!\). For **every** polynomial \(p\), configuration \(y\), and fixed finite word \(A_1\cdots A_d\) of the above operators,
\[
 [A_1\cdots A_d(E_k(F)p)](y)\longrightarrow
 e^{F(y)}[(\operatorname{frame} A_1)\cdots(\operatorname{frame} A_d)p](y).
\]
The same sequence works for all words. See [ExpandingExponential](ExpandingExponential.lean), `Taylor.all_words`. This specifies the limiting graph pointwise. No norm convergence, uniformity as \(d\to\infty\), bounded inverse, or uniqueness among arbitrary approximating sequences is used. The [graph obstruction](GRAPH.md) is relevant when changing the topology.

## The complete normal

Let \(\epsilon=e^{-t}\), \(\Pi_t p(q,\phi)=p(e^{4t/3}q,e^{-t}\phi)\), and let \(H'_r\) have local proper lapse \(r/\sigma\). At finite \(t\),
\[
 {\cal A}_r(t)=e^t\Pi_t(\operatorname{frame} H'_r)\Pi_{-t}.
\]
The factor \(e^t\) compensates for the scale of \(\sigma\). Here \(t\) labels the comparison of configurations. It is not a measured time.

Writing \(K_\phi,K_q\) for the kinetic blocks at lapse \(r/\sigma\), [ExpandingBranch](ExpandingBranch.lean) gives the following exact identity before the last, scalar, transformation. Here \(M\) denotes multiplication by an integrated quantity, \(G\) is the scalar gradient term, and \(U_j\) the degree \(j\) term in the potential with its coefficient, each at the same lapse.
\[
\begin{split}
 K_\phi + U_2 + ic[K_q,M_V]
 &-\tfrac12 a^2\epsilon^{2/3}[[K_q,M_{\mathcal R}],M_{\mathcal R}]
 +\epsilon U_3\\
 &+\epsilon^{4/3}(G+ia[K_q,M_{\mathcal R}])
 +\epsilon^2(K_q+U_4).
\end{split}
\]
After the scalar transformation the surviving normal is
\[
 A_r=K_\phi+ic[K_q,M_V]+z[K_\phi,M_B],\qquad A_r1=0 .
\]
All remainders are finite sums of fixed operators times powers of \(\epsilon\) of exponent at least \(2/3\). This holds for each fixed expression built by sums, products, scalars and commutators with fixed operators. [ExpandingWords](ExpandingWords.lean) proves it before taking pointwise limits on a wave and a configuration. This avoids exchanging limits with unbounded operators.

## What happens to refoliation

With \(\xi^i=v^{-1}q^{ij}(r\partial_j s-s\partial_j r)\) and half-density Lie derivative \(L_X^{1/2}\),
\[
 [\mathcal A_r(t),\mathcal A_s(t)]=i\epsilon^{4/3}D_\xi,\qquad
 [D_X,\mathcal A_r(t)]=i\mathcal A_{L_X^{1/2}r}(t).
\]
[ExpandingAlgebra](ExpandingAlgebra.lean) retains the metric dependence inside \(D_\xi\). [ExpandingLimits](ExpandingLimits.lean) proves that the first bracket vanishes in the limit and the second keeps its form. The [antisymmetric response](Antisym.md) tells exactly how much spatial information is lost if one drops this first bracket too early. A calibrated scalar test at the level of the operator algebra recovers the metric at every finite scale.

These statements do not supply a positive probability law on all \(q,\phi\) or a finite-volume physical norm. The conditional clock uses a positive scalar Fock space at each fixed geometry. Its finite-volume continuation is a separate question.
