# A clock reader can select one order in a universe with no transmission between the events

**Result.** In a finite, reflection-symmetric model, coupling a reader to one of two complementary clock observables selects a unique best ordering of arbitrarily many binary tests. Coupling to the other observable selects the reverse. The ranking follows from one equilibrium state. Every local degree of freedom and the whole state can have full rank. There are no timestamps, initial pure memory, ordered channels or selected trials.

**Limitation.** This is an order of fit to physical records. The systems being ranked have **no mutual interactions in the energy operator**. They cannot communicate through it. Their candidate tests share a clock and neighboring observables. Thus a unique ranking, even with a quantitative witness bound, does not establish a sequence of events. This distinction is part of the result.

The [reader theorem](Reader.md) proves the sign and minimum strength of the effect for an arbitrary finite reader in a specified family. [Exact records](Exact.md) deals with the much stronger requirement of exact agreement. The results below are derivations for this project, without a priority claim.

## 1. What an order is supposed to explain

Take a state $\rho$, an unordered collection of binary questions $A_i$ with Hermitian signs $A_i^2=I$, and simultaneously readable record signs $R_i$. Put $E_i^s=(I+sA_i)/2$ and $F_i^s=(I+sR_i)/2$ for $s=\pm1$. Only the $R_i$ are required to commute with one another. For a proposed list $\pi=(i_1,\ldots,i_m)$ on a subset of the questions, form

$$
C_s^\pi=E_{i_m}^{s_{i_m}}\cdots E_{i_1}^{s_{i_1}},\qquad
F_s=\prod_{i\in\pi} F_i^{s_i},\qquad
S(\pi)=\sum_s\|F_s C_s^\pi\sqrt\rho\|_{\rm HS}^2.
\tag{1}
$$

The Hilbert–Schmidt norm squared is the trace of the product of an operator's adjoint with itself. The branch weights $\|C_s^\pi\sqrt\rho\|_{\rm HS}^2$ sum to one. $S$ lies between zero and one. It is the probability of matching **all** the reports in the hypothetical projective experiment. Equivalently it is the expectation in one static state of the positive effect $\sum_s (C_s^\pi)^\dagger F_s C_s^\pi$. The effect is a comparison of hypotheses. We do not execute a succession of experiments to define the law.

There is a convention here. We evaluate a word acting on the state and compare it with records on that same state. We enumerate every word and grant no input list physical status. Reversing the convention for which end of a written product acts on the state reverses the names of the resulting lists. Calling one end the past is extra physics. Conventional histories use related class operators and record conditions, for example [Hartle (2016)](https://arxiv.org/abs/1608.04145), [Riedel, Zurek and Zwolak](https://arxiv.org/abs/1312.0331) and the [time-symmetric formulation of Gell-Mann and Hartle](https://arxiv.org/abs/gr-qc/9304023).

## 2. The undirected system

The geometry supplied to the **tests** is an unoriented path with $n\ge2$ interior cells and two end cells labelled $0,n+1$. The end cells make the interior tests identical in form. Only interior cells are ranked. Write $i-1,i+1$ for spatial neighbors in either of the two possible drawing conventions. Each cell contains a signal spin $S_i$ and a physical report spin $M_i$. A separate two-spin clock contains $C,B$. With $X,Z$ the usual two-level bit and phase signs, set

$$
K_i=X_{S_i}X_{M_i},\qquad H_i=Z_{S_i}Z_{M_i},\qquad R_i=Z_{M_i},
\qquad K_x=X_CX_B,\quad K_z=Z_CZ_B .
$$

All $K_i,H_i,K_x,K_z$ commute. For commuting signs $U,V$ put $G(U,V)=I-(I-U)(I-V)/2$. It changes sign exactly when both signs are negative. The unordered test at each interior site is

$$
A_i=Z_{S_i}\,G(K_x,K_{i+1})\,G(K_z,K_{i-1}).
\tag{2}
$$

Each $A_i$ is a Hermitian sign. It uses its own signal and the two neighboring pairs, including their reports, together with the common clock. This extensive access to the clock is a real resource. A perfectly insulated copy of every event answer would change the problem.

The joint state is the product of an arbitrary clock–reader state and independent cells

$$
\rho_i=\frac{(I+uK_i)(I+vH_i)}4,\qquad 0<u,v<1 .
$$

This is an equilibrium state with dimensionless energy $-\operatorname{artanh}(u)K_i-\operatorname{artanh}(v)H_i$ on each cell. Both individual spins are maximally mixed. There is no coupling in this energy between different cells or between the cells and clock. The clock energy in [Reader.md](Reader.md) contains an actual coupling to its own memory. No order was supplied to the factors of the equilibrium density matrix.

Reflecting the path and exchanging $X$ and $Z$ on both clock spins preserves the entire test family. Without axis preference in the clock, this is a physical symmetry. The architecture associates complementary clock components with opposite sides of each cell. It supplies a geometry and that association, but no privileged end. A model without that association need not have the effect.

## 3. Statement and the direct two-question diagnostic

Let $x=\langle K_x\rangle$, $z=\langle K_z\rangle$, $\lambda=uv$. The probabilities of $(K_x,K_z)=(-,+),(+,-)$ are denoted by $f,g$. They satisfy $f-g=(z-x)/2$ in every state. The remaining two sectors matter for absolute scores but cancel from order comparisons.

**Ordering theorem.** For $z>x$, the list $1,\ldots,n$ is the unique global maximizer of (1). For $x>z$ the reverse is uniquely optimal. For $x=z$, both lists maximize the score. For neighboring cells the exact difference is

$$
\boxed{S(i,i+1)-S(i+1,i)=\frac{(z-x)\lambda(2+\lambda)}8 .}
\tag{3}
$$

For nonneighbors the difference is zero. Consequently the table of pair differences alone recovers the path and its orientation whenever the gap is nonzero. Each individual score may be in error by strictly less than a quarter of the gap and a threshold at half the gap still distinguishes edges from nonedges. The local gap does not decrease with path length. The probability of correctly matching the entire list generally does decrease.

Every proposed order, including an incorrect one, has exactly uniform probabilities $2^{-m}$ for its outcome strings. Distinct branches of each proposal are orthogonal in the state inner product. This is stronger than merely saying all outcomes are individually fair. Neither ordinary branch probabilities nor the usual vanishing of cross terms selects the winning proposal. The agreement with the specified records does.

## 4. Derivation

Use the Bell basis in each pair. Let $k_i,h_i\in\{0,1\}$ be the negative-sign bits of $K_i,H_i$. Choose the phases so $Z_{S_i}$ flips $k_i$, whereas $Z_{M_i}$ flips $k_i$ with the extra sign $(-1)^{h_i}$. For example the cell vector is

$$
2^{-1/2}\sum_{s=0}^1(-1)^{k_i s}|s,s\mathbin{\oplus}h_i\rangle .
$$

Write $a,b$ for the negative bits of $K_x,K_z$. We can compute on each of these clock sectors even for a nondiagonal clock state. The comparison effects commute with both signs. The cell states are diagonal in $k_i,h_i$, which are independent with mean signs $u,v$.

Expand a proposed product of $m$ projectors. A subset $y$ of its sites contributes the signed product of the corresponding $A_i$, with coefficient $2^{-m}\prod_{i:y_i=1}s_i$. It flips just those $k_i$. The $2^m$ resulting basis vectors are orthogonal and their coefficients have equal magnitude. The signs relating the rows for different outcomes are ordinary binary characters. Their orthogonality proves the branch claims for each basis vector, hence for the whole state.

For the full list, let $D$ be the subset of path edges $(i,i+1)$ for which $i+1$ occurs before $i$ in the proposed list. Let $\bar D$ be its complement. Products of $R_i$ yield the same basis flips as the $A_i$. Relative to the record product the extra sign is

$$
(-1)^{q_T(y)+\ell\cdot y},\quad
T=aD\ \mathbin{\triangle}\ b\bar D,\qquad
q_T(y)=\sum_{(i,j)\in T} y_i y_j\pmod2,\qquad
\ell_i=h_i\oplus a k_{i+1}\oplus b k_{i-1}.
\tag{4}
$$

Here $aD$ means keep $D$ if $a=1$, otherwise take the empty set. To see the quadratic term, a selected neighbor that acts earlier has already flipped its $k$ bit in the expansion. The right neighbor contributes $a$ on precisely the reversed edges and the left contributes $b$ on the others. This is algebra of a candidate product, with no claim that the apparatus traverses the path.

In the fixed $h$ block and on the selected cells, $F_s$ has rank one. Its vector is the same equal-amplitude expansion using $R_i$. Therefore the conditional score, independent of $s$ after normalization, is

$$
\left[2^{-m}\sum_y(-1)^{q_T(y)+\ell\cdot y}\right]^2 .
\tag{5}
$$

The same computation for subsets keeps only edges with both ends selected. When $a=b$, $T$ is empty or the whole induced path, independent of the proposed order. When $a\ne b$, the $\ell_i$ are independent with mean sign $\lambda$ since each uses its own $h_i$ and a distinct neighbor's $k$. For two neighbors an empty $T$ gives $((1+\lambda)/2)^2$ after averaging. A single edge gives $1/4$ for every linear sign by summing the four possibilities. This proves (3).

### Why the global winner agrees with every pair

Let $B_T$ be the adjacency matrix of $T$ with arithmetic modulo two. Squaring (5), substituting the difference $w$ between the two summation words, and summing the first word leaves

$$
2^{-n}\sum_{w:B_Tw=0}(-1)^{q_T(w)+\ell\cdot w}.
$$

A nonzero linear character sums to zero by pairing with a translate. For $B_Tw=0$ the induced subgraph on selected vertices has even degree everywhere. It is a forest, so has no edges, giving $q_T(w)=0$. For the two sectors with $a\ne b$, averaging the linear sign now gives

$$
L_T=2^{-n}\sum_{w:B_Tw=0}\lambda^{|w|}.
\tag{6}
$$

The entire order-dependent part of the score is $fL_D+gL_{\bar D}$. Denote the full edge set by $J$. The intersection of the two kernels lies in the kernel for $J$, since $B_J=B_D+B_{\bar D}$. Hence $L_D+L_{\bar D}\le L_\varnothing+L_J$. For $f>g$ the gap from the forward candidate is at least

$$
(f-g)(L_\varnothing-L_D)>0\quad(D\ne\varnothing).
$$

Strictness holds because a singleton word at an incident vertex is lost. A list with $D=\varnothing$ is necessarily the forward list. Exchanging the two sectors proves the reverse statement. At a tie the same inequality shows both end-to-end lists are optimal. This argument does not rely on reconstructing a long list from independent pair decisions.

For a stronger estimate, $L_\varnothing=((1+\lambda)/2)^n$. Normalize the weights of all words to a product distribution with bit probability $\lambda/(1+\lambda)$. A nonempty $T$ has adjacency rank at least two because of the two-by-two minor at one edge. For fixed free bits the pivot bits are specified. Consequently $L_T/L_\varnothing\le (1+\lambda)^{-2}$. Even at fixed relative separation the absolute all-list score may become very small. The pairwise diagnostic avoids this loss.

## 5. What changes on reading a clock?

At the exactly correlated endpoint $u=v=1$, take initially $K_x=K_z=+1$. All orders have perfect score. Dephasing the physical sign $Z_C$ leaves $K_z=+1$ and makes $K_x$ fair. The forward proposal keeps score one. Every other order scores at most $1/2+(1/2)(1/4)=5/8$ by (6). Reversing the clock basis reverses this result. Either individual readout outcome gives the same scores. The direction is associated with the **basis of the readout**, not whether the displayed sign happened to be positive. A phase flip of the clock with no memory whatsoever selects the same winner even more strongly.

This limiting illustration uses pure joint correlations. The [thermal proof](Reader.md) removes them, replaces application of a channel by a fixed internal interaction, and gives the exact minimum gap for a given report accuracy. Full rank gives a strict best fit and precludes calling the best fit exact. If one instead requires all the reports to be stable and perfectly independently accessible, see [the obstruction](Exact.md).

There is also an immediate static explanation for (3). Its entire signal is a difference of two clock correlations. The tests were designed to turn this difference into an order. One can read those two commuting correlations jointly without reconstructing a history at all. If the record bank is not given a physical role distinct from the event questions, even the choice to use (1) rather than another comparison is additional structure.

## 6. Verification scope

[Score.lean](Score.lean) checks character cancellation, the squared-sum reduction on finite groups and the one-edge bound. [Preference.lean](Preference.lean) checks the weighted kernel inequality, strict ordering from an excluded positive word, path propagation, the pair formula and calibration algebra. [check.py](check.py) independently applies the physical sign projectors in the Bell coordinates for 7,040 cases, including all proposed lists through four sites and every branch in each case. It tests the averaged formula on every reversed-edge set through six sites, the score bounds through nine, all permutations through seven, and an eight-dimensional thermal reader. The general physical constructions, binary matrix reduction and all-size identification are written proofs.
