# When does a record force an exact ordering?

The [clock construction](README.md) ranks approximate fits. Here we ask a stricter question for **arbitrary** finite binary tests and commuting records. Can there be exactly one order with score one? Yes. But its existence costs coherence between different answers in the record bank. Extra independently accessible copies can prohibit it altogether.

## 1. A complete order test

Use the signs, projections and products in [equation (1)](README.md). Let $P$ be the support of $\rho$. The following are equivalent for a proposed list of distinct events.

1. Its score is one.
2. For every outcome string, $C_s^\pi\sqrt\rho=F_s\sqrt\rho$.
3. For every event $i$ the positive projector difference $D_i=E_i^+-F_i^+$ annihilates the ranges $F_t P$ for all joint outcomes $t$ on the set $T$ placed before $i$. Here “positive” identifies the answer $+1$. The difference itself need not be positive.

Indeed score one forces every branch to be captured by its own record projector. Since the branches sum to $\sqrt\rho$ and the projectors are mutually orthogonal, projecting that sum proves condition 2. Summing condition 2 over omitted outcomes gives the same equality on **every sublist**, since a pair of projectors sums to the identity. Apply it to a prefix with and without its last event to obtain condition 3. Conversely apply condition 3 inductively along a candidate product. The negative projector difference is $-D_i$, so either label works.

For a record subset $T$ define

$$
\rho_T=\sum_t F_t\rho F_t,\qquad d_i(T)=\operatorname{tr}(D_i^2\rho_T).
$$

Thus the event is allowed after $T$ exactly when $d_i(T)=0$. This uses no traversal of the list. It is a positive matrix test on the original data. The zero condition is hereditary under deleting members of $T$, by summing the corresponding projected vectors.

**Algorithm.** From the unordered set remove any event allowed after all the others. Put it at the outer end of the proposed product and repeat. If the set becomes stuck, no exact order exists. If there was an exact solution, deleting any chosen event leaves an exact sublist. An allowed last event can be appended to that sublist, proving the greedy rule. A successful run gives the unique order exactly when every removal was forced. A second legal choice at any stage yields a distinct successful list by the same deletion argument. This needs only quadratically many matrix tests, though forming one test explicitly can cost exponentially many outcome labels.

### Three obstructions

* **Stable records.** If each $F_i^\pm$ preserves the support $P$, and a single exact order exists, every order works. The one-event conditions give $D_i P=0$, which now suffices on every projected vector. This includes all faithful density matrices and any set of records commuting with the full state.
* **Insulated copies.** Fix an earlier candidate test $i$. Suppose that for each other event $j$ there is a copy $W_{ij}$ of its report sign, equal to $R_j$ on $P$, commuting with $A_i$ and every $R_k$. The copy may depend on $i$. In any product of record projections on $P$, replace each factor by the corresponding copy by pushing it through the remaining records. The copies can then be passed through $A_i$. The one-event equality gives the desired action, and the copies can be replaced back. Again a single exact order implies every order. A bounded-size candidate test misses at least one of sufficiently many disjoint faithful copies whenever those copies commute with the record bank.
* **Equal boundary roles.** If the test compares $\sqrt\rho(C_s^\pi-F_s)\sqrt\rho$ by any adjoint-invariant norm, the reversed list has exactly the same error. Its matrix is the adjoint. Thus giving identical roles to both sides removes any unique orientation. This is a distinct criterion from (1). Its failure to orient explains why the placement of the record comparison matters.

## 2. What actually reading the record bank can do

Suppose a subset $J$ of the reports is read by an ideal unread projection, replacing $\rho$ by $\rho_J$. The new legality test is $d_i(T\cup J)=0$. For projection differences $D_i^2$ commutes with $R_i$, by expanding $(E_i^+-F_i^+)^2$. Including $i$ in the pinching set therefore changes nothing in this test.

An order exact on $\rho_J$ is also exact on $\rho$. More strongly, take any exact order on $\rho_J$. Removing all members of $J$ and reinserting them **at the beginning** in their original relative order still works. For events outside $J$, membership of pinned reports in the predecessor set is immaterial. For members of $J$, moving them earlier can only remove constraints. In fact the members of $J$ can be permuted freely at the beginning, by the same argument. This does not in general permit moving a pinned event later across an unpinned one, because the pinned test could then acquire a new unpinned predecessor.

Reading **all** records leaves either every order exact or none. It cannot create a new exact fit. For an auxiliary clock separate from the record bank, a different possibility exists. Its readout can eliminate some previously exact alternatives. Even there, if a common list works for the unread mixture, it works on the original state. For each difference $C_s^\pi-F_s$ annihilate every clock-projected component of $\sqrt\rho$ and sum. The pure-clock illustration in [the construction](README.md) starts with all lists fitting exactly.

## 3. Price of rejecting adjacent swaps

Let $i_1,\ldots,i_n$ be exact, $T_j=\{i_1,\ldots,i_j\}$, and $S$ be von Neumann entropy in bits. Define

$$
d_j^*=d_{i_j}(T_{j-1}\cup\{i_{j+1}\}),\qquad 1\le j<n .
$$

This is the squared defect of the test pushed past its immediate neighbor. The adjacent transposition fails exactly when $d_j^*>0$. Other predecessor sets are unchanged or smaller. In particular uniqueness requires every such defect to be positive. These are local consistency costs, **not** the full failed-history probabilities.

**Entropy theorem.**

$$
\boxed{2\sum_{j=1}^{n-1} d_j^*
\ \le\ S(\rho_{T_n})-S(\rho_{T_1})
\ \le\ \log_2\dim\mathcal H-S(\rho).}
$$

Thus at maximal defect a chain of $n$ distinguishable neighbors requires at least $n-1$ bits of entropy deficit. This is a coherence budget in the supplied state. It is not an entropy increase observed over a duration.

**Proof.** Since $D_{i_j}^2$ commutes with its own report, the pre-swap defect on $\sigma=\rho_{T_j}$ is zero and the post-swap defect on $\bar\sigma=\rho_{T_{j+1}}$ is precisely $d_j^*$. Write $U=R_{i_{j+1}}$. Then $\bar\sigma=(\sigma+U\sigma U)/2$. Let $P_0$ project onto the support of $\sigma$ and $Q=D_{i_j}^2$. The difference of two projections is a Hermitian contraction. Thus $0\le Q\le I-P_0$, since the pre-swap test has zero expectation.

Diagonalize $P_0 U P_0$ on its support space $P_0\mathcal H$, in an orthonormal basis $u_k$ with eigenvalues $c_k\in[-1,1]$. Put $p_k=\langle u_k|\sigma|u_k\rangle$. The spans of each $u_k,Uu_k$ are mutually orthogonal by construction. Measuring the pair of states $\sigma,U\sigma U$ only to resolve these spans, retaining each within-span state, is a pinching operation. The two pinched states have identical block probabilities $p_k$, and in block $k$ are pure with overlap $c_k$. The information of the equal-weight binary ensemble cannot increase under pinching, by relative-entropy monotonicity applied to the two states against their mean. Consequently

$$
S(\bar\sigma)-S(\sigma)\ge
\sum_k p_k\,h_2((1+c_k)/2)\ge\sum_k p_k(1-c_k^2)
=\operatorname{tr}[(I-P_0)U\sigma U]\ge2d_j^* .
$$

The binary entropy bound follows by expanding
$1-h_2((1+c)/2)=(\ln2)^{-1}\sum_{m\ge1} c^{2m}/[2m(2m-1)]$.
The coefficients are positive and sum to one at $c=1$. The trace identity follows by compressing $U P_0 U$ to $P_0$ and squaring $P_0 U P_0$. Summing the inequalities telescopes.

**Sharpness.** Use a line of cells with record $R_j=Z_{M_j}$. Each cell $j>1$ has a sign $K_j=X_{S_j}X_{M_j}$ and an independent local activity flag. In the active block with weight $s_j$, take $(I+K_j)/4$ on the two spins. In the inactive block take $I/4$. Set $B_j=K_j$ in the active block and identity otherwise. Take $A_i=R_i B_{i+1}$ for $i<n$, $A_n=R_n$ and independent cells. The first record can be maximally mixed. The displayed order is exact. Pinching report $j$ costs exactly $s_j$ bits and gives $d_{j-1}^*=s_j/2$. Every inversion of a neighboring pair with $s_j>0$ is prohibited. For all $s_j>0$ this forces a unique list. The construction hides a directed dependency in the tests and is used to show sharp constants only. In particular arbitrarily weak exact uniqueness alone is cheap.

## 4. Cost of an almost independent witness

For the same adjacent pair, suppose a sign $W$ commutes with the earlier test, all records, and predicts the next report $U$ with error $e$. That error is unchanged by pinching $T_j$. In a purification $\psi$ of $\rho_{T_j}$, $D=D_{i_j}$ annihilates both $\psi$ and $W\psi$. Also $\langle W\psi,U\psi\rangle=1-2e$. Project off the ray $W\psi$ and use contractivity to get

$$
d_j^*=\tfrac12\|DU\psi\|^2\le2e(1-e).
$$

This is sharp. Let the next record be $Z$ on a qubit in $\sqrt{1-e}|0\rangle+\sqrt e|1\rangle$ and take a witness fixed at the positive sign. Let the earlier event equal its own report times the reflection about this qubit state, acting independently of the earlier report. The same calculation gives equality. To make both labels fair, mix equally with the sign-reversed version using an accessible classical tag to control the reflection and a disjoint copy as witness. This sharpness example intentionally supplies a pure conditional correlation.

If the pre-swap defect is $d>0$, the triangle inequality gives the more general upper bound $(d+(\sqrt d+2\sqrt e)^2)/2$. One must measure errors on the relevant sector. A large unconditional sample can conceal errors confined to rare selected readings.

[Records.lean](Records.lean) proves branch separation, the stable-support and insulated-copy word identities and greedy elimination. [Price.lean](Price.lean) proves the real inner-product estimates applicable also by realification, the weighted price step and telescoping budget. [Clock.lean](Clock.lean) includes the adjoint identity. The support reductions, entropy monotonicity, scalar entropy series and example embeddings are written proofs.
