# Two stationary worlds with the same observed intervention table

**A switch can be an exact symmetry of one stationary universe, while a second universe with exactly the same visible data has no such switch.** The difference can disappear into a single hidden selector. In the first universe every effective switch has to reach beyond its own laboratory. Under an explicit set of conserved quantities there is a sharp threshold of three sites for a generator of the switch.

The examples use the equilibrium model in [Joint-test.md](../../Joint-test.md). The analysis below adds a requirement missing from comparison of equilibrium preparations. We ask whether an assignment of one switch value can be paired reversibly with the opposite assignment **inside the same law**, without changing the other switches or retuning any energy. The matching acts on complete solutions. All the other equations must still hold. A transformation of the whole solution and a physically available operation inside a lab are distinct assumptions.

## 1. A test without a timeline

In a finite stationary state $\rho$ let $Z_i$ be commuting binary programs with a uniform joint distribution. Assume $\rho$ is block diagonal in these programs. A reversible switch is a unitary $F_i$ with

$$
F_i^2=I,\qquad [F_i,\rho]=0,\qquad F_i Z_i F_i=-Z_i,\qquad
[F_i,Z_l]=0\quad(l\ne i).
$$

We can separately ask that all $F_i$ commute, that they preserve specified physical terms and that they leave specified records alone. A law with biased programs can instead be tested by seeking isometries between *normalized* setting blocks, omitting the relative program weights. A classical switch is a permutation satisfying the same conditions.

The unitaries are possible transformations of the state space. They need no clock, succession, initial condition, reset, ordering of sites or propagation equation. Acting by such a symmetry on the unconditional state leaves it unchanged. The content is that it maps each **entire conditional state** onto the opposite one and intertwines their records. A freely selected act, a generator accessible to an inhabitant or the realization of any path between states is a further question.

**Necessary spectral test.** Denote the normalized block at program string $z$ by $\rho_z$ and its string with coordinate $i$ flipped by $z^{(i)}$. A switch requires identical eigenvalue multisets, including multiplicities, for $\rho_z$ and $\rho_{z^{(i)}}$. In particular their purities $\operatorname{tr}(\rho_z^2)$ must agree. Tensoring both with the same independent finite ancillary state cannot cure a purity mismatch, since purities multiply and the ancillary purity is positive.

For equal finite dimensions, identical spectra of all blocks also suffice for *commuting* switches if no other protection is requested. Identify a common eigenbasis index across blocks, map $z$ to $z^{(i)}$ and leave the index unchanged. For classical configurations, this is the same test on the multiset of atom probabilities. Restricted access and additional conserved quantities can give stricter tests.

**What an ordering test adds.** For classical configurations test a candidate ranking of labs, requiring each switch to preserve a common clock label and all reports earlier in that candidate. At every single switch comparison, for each fixed value of the protected tuple, the two lists of atom probabilities in that tuple must be the same multiset (including any zero atoms on the specified configuration spaces). These edgewise requirements suffice simultaneously, without adding any hidden states. In each full setting block sort atoms by probability, clock label, then lexicographically by reports in the candidate order, resolving remaining ties arbitrarily. Match the same list index in all blocks. The sorted prefixes agree exactly across each tested switch because their multiplicities agree. The resulting involutions commute. No ranking is selected in advance. One can test all candidates.

On uniform finite blocks of equal size this criterion reduces to equality of protected report probabilities. Arbitrary rational probabilities can be made uniform by splitting each atom of positive probability in proportion to its weight with one common denominator, restricting attention to the occupied support. **That changes the microscopic system.** The following two models show why that freedom is consequential.

## 2. Marginalizing the hidden selector destroys the symmetry

There are $n\ge3$ labs and $m$ unordered cells, distinct masks $B_i$, a uniform label $k$ with one symbol per lab, and signs $z_i,u_i,v_i$ for program, internal control and lamp. Define

$$
 g_{ij}=|B_j\setminus B_i|,\quad h_i(k)=\mathbf1_{k=i}-1/n,\quad
 G(k,u,v)=\sum_{ij}h_i(k)g_{ij}u_i v_j .
$$

Take a uniform program distribution and normalized conditional law

$$
 P_z(k,u,v)=\frac{\prod_i(1+r z_i u_i)}{n\,2^{2n}}\big[1+\lambda G(k,u,v)\big],
 \qquad 0<r<1,\qquad \lambda>0,\quad \lambda\max|G|<1.
 \tag{1}
$$

These are the entire microscopic coordinates of the first realization, encoded diagonally in the corresponding orthonormal basis. The other realization in §3 will extend them. Equation (1) permits replacement of a local field or conditioning on its internal program, with identical observed predictions.

Write $C_{il}=\sum_j g_{ij}g_{lj}$, $q=2r/(1+r^2)$ and $L=(1+r^2)^n/(n2^{2n})$. Then

$$
 \operatorname{tr}(\rho_z^2)= L\left[
 1+\frac{\lambda^2}{n^2}
 \left((n-1)\sum_i C_{ii}-q^2\sum_{i\ne l}z_i z_l C_{il}\right)\right].
 \tag{2}
$$

**Proof.** Squaring the program factors and normalizing them gives independent signs of mean $qz_i$. The lamps are summed uniformly, so the linear term in $G$ vanishes and the square retains only matching lamp indices. The average of $h_i(k)h_l(k)$ is $(n\mathbf1_{i=l}-1)/n^2$. Multiplying by the sum of the squared baseline probabilities gives (2).

At the all-positive program the difference in purity caused by flipping $i$ is

$$
  \operatorname{tr}(\rho_{+^{(i)}}^2)-\operatorname{tr}(\rho_+^2)
    =\frac{4L\lambda^2q^2}{n^2}\sum_{l\ne i} C_{il}.
 \tag{3}
$$

In a strictly nested chain each nonmaximal mask shares a responding target with another nonmaximal mask, namely the largest one. Hence (3) is **strictly positive for every nonterminal switch**. No reversible state-preserving switch of that program exists on these degrees of freedom, even using an arbitrary global coherent unitary. The last site has a zero gain row and can flip both $Z_i,U_i$ without affecting anything else. The result extends to a bank of conditional probes and copies whose purity given $k$ is constant in $k$, by multiplication by that common purity.

More generally, (3) vanishes exactly when no target appears in both row $i$ and another row. In this case a symmetry exists by simultaneously flipping $Z_i,U_i$ and every $V_j$ with $g_{ij}>0$. Each term in $G$ is unchanged because no such $j$ has another incoming term. This classifies individual unrestricted switches completely for (1). The available switches commute, since they are fixed sign flips. With overlapping responses the purity mismatch is a quantitative obstruction. The trace distance of any unitarily transformed block from the desired block is at least half the absolute purity difference, by testing the traceless difference against the sum of the states minus identity, which has operator norm at most one.

## 3. The same data with exact commuting switches

Add a central selector with a cell $\alpha$, source and destination addresses $a,b$ and a sign $\tau$. Use the uniform product reference weight, including $a=b$. All ordered address pairs occur, without any order restriction. Replace $1+\lambda G$ in (1) by

$$
  [1+\eta\tau\,\mathbf1_{\alpha\notin B_a}u_a]\,
  [1+\zeta\tau h_a(k)\mathbf1_{\alpha\in B_b}v_b],
  \qquad 0<\eta,\zeta<1 .
 \tag{4}
$$

Summing over the selector yields exactly (1) at $\lambda=\eta\zeta/(mn^2)$. The two linear terms vanish on summing over $\tau$, and the cross term counts precisely the cells in $B_b\setminus B_a$. Each factor has finite logarithm. The Hamiltonian is the sum of their negative logarithms and those of the program factors, with one central site and the separate labs as sites. Each addressed factor can be split into one central-to-lab factor for each possible address, inactive elsewhere.

**Construction.** Define $F_i$ by the following mask of sign changes. These rules are simultaneous.

- Flip $Z_i,U_i$.
- Flip $\tau$ exactly on $a=i,\ \alpha\notin B_i$.
- Flip $V_b$ exactly on $a=i,\ \alpha\notin B_i,\ \alpha\in B_b$.
- Preserve the other signs, $k,\alpha,a,b$ and any additional probes prepared from $k$.

No rule depends on a sign that can be changed. Hence the maps are commuting involutions. Each pin $z_lu_l$ is unchanged. Where the first factor in (4) is active its product $\tau u_a$ is unchanged. Where the second factor is active its $\tau v_b$ is unchanged. The permutation unitaries preserve **every term of one fixed Hamiltonian**, and therefore its Gibbs state, under arbitrary changes of the corresponding scalar interaction strengths. The controlled probes may be quantum and need not commute with each other on the same qubit across different labels. Leaving $k$ fixed suffices.

A lamp at $j$ is changed on some solutions exactly when $g_{ij}>0$. In particular all the records protected by a compatible ranking are fixed pointwise. For nested masks these are precisely changes toward larger masks. Incomparable masks give changes both ways. This is the order inferred from the data in [the joint test](../../Joint-test.md). The order is not an extra switch rule. The asymmetric roles of $U$ and $V$ and the nested membership pattern are still physical resources.

**Where the opposite purity verdict comes from.** Discarding the selector in (4) gives the exact law (1) for every program. The logical flip in (4) acts on some of what is discarded. It therefore need not descend to a unitary on (1). The total states are different. This comparison does not contradict the invariance of spectra under a unitary on the full space.

## 4. What physical support does the switch need?

Use the site partition above and require the dial label itself to be preserved. For any fixed program $z$, a change to $z^{(i)}$ changes the joint law of $(K,V_j)$ by total variation

$$
 \frac{2r\lambda(n-1)}{n^2}g_{ij}.
$$

Indeed summing out $u$ and other lamps gives signed difference $\pm r\lambda h_i(k)g_{ij}v_j/n$ at each atom. A unitary leaving both $K$ and $V_j$ invariant cannot implement that change. The marginal of $\tau$ alone changes by total variation

$$
  \frac{\eta r}{nm}(m-|B_i|).
$$

To obtain this, sum over lamps and controls in (4) and use $\mathbb E[\tau]=\eta r\sum_l z_l(m-|B_l|)/(nm)$. Thus every effective switch must touch its own lab, the center, and every responding lab. The displayed formulas also lower bound the error of any putative switch that fails to reach the corresponding register. The construction attains this support for every effective switch. Its support taken over all solutions can be large.

There is a further distinction between the support of this transformation and the number of sites needed in an individual summand of a generator.

### A sharp threshold under exact conservation

Require conservation of the selector coordinates $(k,\alpha,a,b)$ and of each physical energy term. In an active block $a=i,\ b=j,\ \alpha\in B_j\setminus B_i$, conservation implies commutation with the three signs

$$
 D_1=Z_i U_i,\qquad D_2=U_i\tau,\qquad D_3=\tau V_j.
$$

Here the symbols denote diagonal operators. Each active interaction has two different energies, since $h_i(k)$ never vanishes. A nonzero matrix element between configurations of identical parities that changes $Z_i$ must also change $U_i,\tau,V_j$. This applies to coherent matrix elements and to permutations.

1. **Lower bound.** Every operator that is a sum of terms on at most two sites has zero matrix element between such pairs. If the sum preserves $(k,\alpha,a,b)$ and all terms, it therefore commutes with $Z_i$ in this block. Sums and products of such conserved operators continue to commute with $Z_i$ there. They cannot generate the switch. Individual summands need not be conserved for this argument.
2. **Attainment.** Expand $F_i$ over selector projectors. Each summand is one selector projector times the sign flips just specified, involving only the center, the source and at most one other lab. These summands commute and conserve all the terms. Thus $F_i$ itself is a Hermitian sum of at most three-site terms with $F_i^2=I$. Its spectral calculus gives the same involution, for example $\exp[-\mathrm i\pi(I-F_i)/2]=F_i$. This identity asserts membership in the generated algebra. It supplies neither a clock to run a gate nor access to that algebra by a single lab.

The bound is for *generators preserving those constraints*. A product of unprotected one-site gates may flip several signs at once. Such factors can violate the conserved terms in isolation and are not covered. The site count also depends on which registers are physically grouped. There is no asserted spatial distance or causal speed.

**Quantitative version.** For any two-site sum $L$ compressed to one fixed active block, even without exact parity conservation,

$$
     \|[L,Z_i]\|\ \le\ \sum_{\ell=1}^3\|[L,D_\ell]\|.
 \tag{5}
$$

Use the operator norm and apply the three commuting contractions $T_\ell(L)=(L+D_\ell L D_\ell)/2$. The product removes matrix elements changing a parity. The remaining matrix elements still cannot flip all four signs, so the product commutes with $Z_i$. The distance of $L$ to the product is bounded by the telescoping sum of $\|L-T_\ell(L)\|=\|[L,D_\ell]\|/2$. This proves (5). Flipping $Z_i$ alone attains equality. Compression here says nothing about leakage between selector blocks.

**Minimum record disturbance.** If $(k,\alpha,a,b)$ and each interaction and pin are fixed, any exact switch reverses $V_j$ on every active block linking $i$ to $j$, by the three parities. The probability of the union of these blocks is exactly $g_{ij}/(mn^2)$ given any program. Summing over the two signs of $\tau$ and all lamps removes both factors for the marginal of $(\alpha,a,b,k)$. Our map acts on $V_j$ only there. This gives a sharp lower bound on the probability of changing that lamp, using the squared matrix elements of the unitary as transition weights in the displayed classical basis. This is a mathematical coupling of configurations, without a stipulated sequence of measurements.

## 5. What is and is not resolved

The hidden selector shows that even simultaneous reversible alternatives inside one fixed stationary model, with pointwise preservation of protected reports and individual terms, do not force temporal evolution. The switch is a symmetry changing complete solutions. It reaches into exactly the apparatus which makes the response possible. A change at the source alone is a stricter demand and fails here. If the entire microscopic system is known to be (1), even the global stationary symmetry is excluded for every responding switch on a chain of three or more sites.

The model does not explain why a lab would have control over all the required degrees of freedom. A conclusion that this particular branch matching is an autonomous act would simply assume that access. The generator threshold says where a physical derivation of access would need additional resources, under explicit conservation hypotheses.

## Verification

[Stationary.lean](Stationary.lean) verifies the commuting flips, individual conserved parities, lamp criterion, protected submask conclusion, cross-term sum identity and positive incident sum in (3), and the four-sign and two-site matrix-element obstruction. The spectral reductions, probability expansions, support and norm arguments are written proofs. [check.py](check.py) uses exact integers and fractions for three masks of sizes $3,0,1$ with $\eta=9/10,\zeta=15/16,r=2/3$. It verifies all 82,944 full configurations, the 1,536 marginalized conditional probabilities, all switch comparisons for the support distances and sharp lamp costs, and all 256 pairs of active parity patterns. Purity increases for the two responding switches are both $13/373248$. The examples use no empirical observations or temporal data.

These are AI-assisted research notes for review. No priority claim is made.

[Cycles.md](Cycles.md) treats a different demand, simultaneous protection of each other’s reports on a square of settings. It gives sharp costs for noncommuting switches on uniform blocks.
