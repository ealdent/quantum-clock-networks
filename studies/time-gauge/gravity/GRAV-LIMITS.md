# Which limiting operations can look like a clock?

The stationary Einstein–scalar test algebra gives three different answers depending on when the constraints are imposed. The difference can be measured by a mean squared norm. All three statements below are proved in Lean on the same algebra, using the same quotient and the same choice of physical inner product. They do not classify other quantizations.

| Operations admitted | What can be obtained |
|---|---|
| Finite operations already defined on physical states, then weak limits | Only multipliers in the gravitational label \(\theta\). All gravitational polynomials occur. |
| Operations on test representatives with a bounded incoming mean square along a subnet | Only joint position multipliers. Every joint polynomial occurs as a strong limit on all tests, with the minimum limiting cost. |
| Arbitrary operations on test representatives, imposing independence of representatives only in the limit | Every linear action from scalar variance polynomials to scalar Hilbert vectors, applied coefficientwise in \(\theta\). Mixing different \(\theta\) values remains obstructed. |

The first statement is in [GRAV-OBSERVABLES](GRAV-OBSERVABLES.md). For the second and third, take \(\Omega\) from [GravStationary](GravStationary.md) and \(J\) from [GravJoint](GravJoint.md). Both the variance \(T\) and the gravitational label \(\theta\) here carry the positive exponential prior \(\mu\). These are norm choices. Each member \(A_i\) of a net is a finite word combination as in the first statement. We ask for
\[
 J\Omega(A_i p)\rightharpoonup V(\Omega p)
 \quad\text{for every original test }p.
\]
Weak convergence is tested against every physical Hilbert vector, including vectors outside the polynomial subspace. Requiring convergence for every representative rules out a spurious dependence on the choice of polynomial section. Only the limit has to respect the physical equivalence relation. A net can depend on a finite collection of test inputs and a tolerance. This is weaker than requiring a sequence indexed by a single spatial resolution, or laboratory operations with a uniform implementation.

## Measuring the price of a limit

Write \(S_w p\) for the surface polynomial in the scalar field at fixed gravitational value \(w\). By [GravInsertionWords](GravInsertionWords.lean), each word combination has a single test \(b\) satisfying
\[
 \Omega(Ap)=\Omega(bp)\quad\text{for every }p.
\]
The profile \(S_w b\) is unique for every \(w\), even though \(b\) itself need not be unique. It is obtained by integration by parts on the spatial constraint. Define the cost
\[
 B(A)=\int d\mu(t)\int d\mu(w)\,\mathbb E_t[|S_w b|^2]
      =\operatorname{Re}\langle J1,J\Omega(b^*b)\rangle
      \ \ge\ \|J\Omega(b)\|^2.
\]
Here \(\mathbb E_t\) is the centered Gaussian cylinder functional of variance \(t\). The left side measures size **before** averaging the scalar fluctuations. The right side averages the fluctuations first. This cost need not equal an operator norm, energy or experimental resource count.

If \(B(A_i)\) fails to tend to infinity, the limit acts as
\[
   (V p)(t)(w)=(V1)(t)(w)\,p(t,w)
\]
almost everywhere for every bivariate polynomial \(p\). The proof needs just one finite bound attained cofinally. The contrapositive applies even to nets with no uniform operator bound. For every \(s\ne0\), **any** imitation of the corrected metric dilation \(U_s\) of [GravJointRate](GravJointRate.md) has \(B(A_i)\to\infty\).

### Why a bound suffices

For real orthonormal Fourier smearings \(f_j\), with \(x_j=S_w C_{f_j}\), put
\[
 L_j(T^d)=x_j^{2d}/(2d-1)!!,\qquad L_j(1)=1
\]
and extend linearly. For a complex polynomial \(q\), these probes each have mean \(q(t)\), common variance \(D_q(t)\) and zero centered cross terms. With \(P_n=\sum_{j<n} L_j(q)\), Gaussian Cauchy–Schwarz gives
\[
 \left|\mathbb E_t[cP_n]-nq(t)\mathbb E_t[c]\right|^2
 \le nD_q(t)\mathbb E_t[|c|^2].
\]
This is an exact finite statement at every \(t\ge0\). Use \(c=S_w b_i\). Multiply the discrepancy by \(h=(1+|q|+|D_q|)^{-1}\). Both \(h\) and \(hq\) induce bounded operators and \(h^2D_q\le1\). Integrate the bound in both coordinates. At a cofinal cost bound \(B\), weak lower semicontinuity and linearity yield
\[
 n^2\|h(V(q)-qV1)\|^2\le nB
\]
for every positive integer \(n\). This forces the scalar multiplication identity since \(h\) never vanishes. The Chern multiplier always intertwines the incoming action. Its graph is weakly closed, so the scalar identity extends to every polynomial in both variables. This reasoning avoids commuting an unbounded multiplier through a weak limit.

### A construction with the optimal cost

For \(p=p(T,\theta)\) use \(b_n=n^{-1}\sum_{j<n} L_j(p)\), leaving powers of \(\theta\) untouched. These are actual tests with \(\Omega b_n=p\). For any fixed test \(a\),
\[
 \|J\Omega(b_n a)-J(p\,\Omega a)\|^2
 \le n^{-1}\operatorname{Re}\langle J\Omega(b_*^*b_*),J\Omega(a^*a)\rangle,
\]
where \(b_*\) is the canonical representative using the unit constant smearing. Moreover,
\[
 B(M_{b_n})=\|Jp\|^2+\frac{B(M_{b_*})-\|Jp\|^2}{n}.
\]
This provides one sequence for all inputs. The lower bound follows from the seed, and the sequence reaches it in the limit. In particular \(T\) can be read in this way without enabling any displacement of \(T\).

## What an unrestricted limit can manufacture

Given **any** complex-linear \(F:\mathbb C[T]\to L^2(\mu_T)\), there is a net of scalar position multipliers alone, without a normal or a derivative, whose outputs converge in norm on every original test to
\[
 V\left(\sum_j p_j(T)\theta^j\right)(t)(w)
   =\sum_j F(p_j)(t)\,w^j .
\]
This includes either direction of the corrected dilation. No time flow can be inferred solely from the existence of this kind of limit.

For a finite test list of scalar cylinders, the span of all their scalar dilates is finite dimensional. The unit Gaussian inner product is definite, so every prescribed linear functional on that span is represented by insertion of a single polynomial. Apply this to the coefficient of \(T^k\) of the expectation. Taking the even part of the representing polynomial and clearing its inverse dilation gives an actual insertion \(c\) with
\[
 W(cb)=T^d [T^k]W(b)
\]
simultaneously on the whole list, for a common integer \(d\). Here \(W\) is the scalar variance polynomial. The clearing step uses one spare smooth field direction orthogonal to a finite list of smearings. It also lets us multiply the right side by any additional polynomial. Every ideal \(T^d\mathbb C[T]\) is dense in the chosen scalar Hilbert space by the earlier Fourier uniqueness proof. Combining the finitely many required coefficients approximates any \(F\) on the list. Directing the construction by finite lists and inverse tolerance gives the asserted net. Transporting the same net along all gravitational monomials proves the joint result.

A limitation survives even this procedure. Each [coherent reference projection](GravConditional.md) mixes gravitational values, and its action on \(1,\theta\) violates the Chern multiplier graph. Hence no finite word net can realize those projections in this sense, regardless of cost. An interpretation based on these phase-sensitive readings requires extra physical operations.

## Proof index

All module names in this list have the prefix `GravInsertion`.

- **Spare, Dual, Scale, Coefficient, Density, Joint** prove exact coefficient extraction, finite simultaneous approximation and the imitation theorem.
- **Noise, Cost, Mask, Integral, Budget, Weak, Rigidity, Graph, Divergence** prove the finite bound, weak limit, diagonal action and mandatory divergence.
- **Words, Coherence** treat arbitrary finite word combinations, the intrinsic cost and the coherent measurement obstruction.
- **Average, Pairing, Section, Optimal** give the empirical construction, error bound and limiting optimum.
