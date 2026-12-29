# Local tests for the contact prescription

[MultiLocal.lean](MultiLocal.lean) takes an arbitrary type of atoms $L$. A polynomial represents a finite sum of products of integrated local quantities. At the evaluation $x:L\to\mathbb R$, all equalities below are scalar equalities. No variation is applied to an equality known only at $x$.

The chosen kinetic operator $K_N$ annihilates constants and individual atoms and acts on products by

$$
K_N(fg)=(K_N f)g+f(K_N g)+2\Gamma_N(f,g).
$$

The biderivation $\Gamma_N$ contracts two distinct factors and uses the ordered atom $N(a,b)$. This prescribes the removal of a single-factor contact term. The real Hamiltonian is $H_N=-K_N+U_N$ with $U_N$ acting by multiplication. For $\delta_u$, extend the atomic change $u:L\to L$ by Leibniz.

## Necessary and sufficient tests

[LocalHamiltonian.lean](LocalHamiltonian.lean) proves that the following rules are equivalent to the corresponding identities on **all** polynomials. Each entry denotes its value under $x$.

* `delta_delta_iff` gives $[\delta_u,\delta_v]=\delta_w$ iff $u(v(a))-v(u(a))=w(a)$ for every atom.
* `delta_H_iff` gives $[\delta_u,H_N]=-H_A$ iff $u(U_N)=-U_A$ and $u(N(a,b))-N(u(a),b)-N(a,u(b))=-A(a,b)$.
* `HH_iff` assumes both atomic contractions are symmetric after evaluation. Then $[H_N,H_M]=\delta_S$ iff $2(M(U_N,a)-N(U_M,a))=S(a)$ and the following expression is unchanged after swapping $N,M$.

$$
N(a,M(b,c))+N(b,M(a,c))+N(c,M(a,b)).
$$

The first two brackets can be tested on atoms, or on constants and quadratic products, respectively. The last needs atoms and cubic products. [LocalKinetic.lean](LocalKinetic.lean) proves that the displayed three-term expression is the only obstruction to kinetic commutation, and that it extends to every degree.

## Why the order of a pair matters

For exactly symmetric atom maps the three-term test is the cyclic sum. Symmetry of the inner pair after the outer contraction also suffices, by `CyclicAt.triple`. If symmetry is known only at $x$, the cyclic form alone is insufficient. The theorem `pointwise_not_enough` uses $L=\mathbb R^2$, $x(a)=a_1$, $N(a,b)=(a_1b_2+b_1a_2,0)$ and $M(a,b)=(0,a_1b_2-b_1a_2)$. The antisymmetric component of $M$ is invisible to $x$ but becomes visible to the next contraction by $N$.

These results are for formal expressions. They leave the geometry of each atom, preservation of relations under the operators, the regulator interpretation and a Hilbert-space realization to separate arguments.
