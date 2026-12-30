# A finite test for a memoryless record without a time parameter

How far can a sequence be trusted if every observed transition has depended only on the last answer? In an unrestricted classical device there need be no finite test. An internal counter can determine when the rule first changes. Projective quantum measurements on a fixed system, with no updates beyond projection, obey a more restrictive law.

This result underlies [MARKOV-DEPTH](MARKOV-DEPTH.md). There is **no translation, energy or topology assumption** in the theorem below. Even the set of available questions can be finite. This separates a constraint of measurement from one imposed by the concept of time.

## 1. The two ranks

Represent a specified answer by a label $i$, an involution $R_i=R_i^*$ and the projection $P_i=(I+R_i)/2$. Each label has a complementary label with reflection $-R_i$. Use one normalized preparation $g$. The probability of a word is the squared norm of the product of the listed projections on $g$, in chronological application order. One can purify a mixed preparation and let the same projections act on the system factor, so the result also applies to mixtures. Each run must start afresh.

Suppose the candidate law is a fair first answer and transition probabilities $(1+C_{ij})/2$, with $C$ symmetric and negating a label negating its row. For ordinary unsigned question labels $s,t$ and specified signs $\sigma,\tau$, $C_{ij}=\sigma\tau C(s,t)$. Use two notions of rank.

* $d$ is the complex dimension of the span of $X_i=R_i g$.
* $r$ is the real Gram rank of the candidate $C$, the least dimension in which it is represented by real scalar products. For a measured pair table of the candidate form, $C_{ij}=\operatorname{Re}\langle X_i,X_j\rangle$ by the mismatch formula. Thus $d\le r$ and $r$ can be determined from exact data. For infinitely many labels one takes the supremum over finite submatrices.

**Theorem.** Agreement on all records through $\max(3,d+1)$ implies agreement on every record. A known upper bound on $d$ suffices in its place. In particular agreement through $\max(3,r+1)$ suffices with **no hypothesis on the dimension of the apparatus**. Each bound is sharp for each integer rank at least two. In the special case $d=1$ agreement through two suffices. Here and below a finite cutoff requires a finite stated rank.

If a question is selected from previous answers, each path is still an ordinary record with fixed labels on that path. The result therefore includes adaptive schedules and mixtures of policies. It says nothing about uncontrolled changes in the device, inserted unitaries, general instruments with the same effects, or arbitrary state resets.

## 2. Proof

Write $W_n$ for the complex span after at most $n$ answers. Products of at most $n$ reflections on $g$ span the same space. For $d\ge2$ take $n=d-2$. By [the repeated-question identity](MARKOV-DEPTH.md#2-the-information-in-a-repeated-setting), agreement through $n+3$ implies that every operator
$$
                  J_{ij}=R_iR_j+R_jR_i-2C_{ij}I
$$
kills $W_n$. The crucial step is to prove it then kills $W_{n+1}$ whenever $d\le n+2$. We give the proof because this is a setting where a formal proof found a useful simplification. An earlier argument using continuous changes of labels to separate dependent pairs was unnecessary.

**Independent first vectors.** For a linear map $A$ killing $W_n$, consider
$$
                 A R_{i_1}\cdots R_{i_{n+1}}g .
$$
Interchanging neighbors negates this vector. Indeed the anticommutator reduces on the shorter suffix to a scalar, and the corresponding shorter term is killed by $A$. It is therefore alternating, with repetitions giving zero. It depends complex linearly on each $X_{i_j}$ in the sense that all linear relations are respected, by moving this factor to the rightmost position. Now $A=J_{ij}$ commutes with $R_i$ and $R_j$ by their involutivity. So the expression vanishes if either index occurs. If $X_i,X_j$ are independent, at most $n$ other first vectors are required to extend them to a basis. There cannot be $n+1$ distinct remaining basis factors. This proves the claim for this pair. The Lean version performs the same reduction by induction on the number of additional basis labels.

**Dependent first vectors.** Let $X_j=zX_i$ with $z\ne0$, and write $D=R_j-zR_i$. This relation is complex. It need not be a real linear relation among the observables. We have $Dg=0$. Anticommuting $D$ through a word of length at most $n+1$ produces a scalar multiple of a shorter word at each interchange and ends with $Dg$. Thus $D W_{n+1}\subset W_n$. Because $D$ commutes with $J_{ij}$, $J_{ij}W_{n+1}\subset\ker D$. On this kernel,
$$
                   z J_{ij}=(1+z^2-2z C_{ij})I.
$$
The coefficient is zero by applying the equation to $g$. Hence $J_{ij}^2$ vanishes on $W_{n+1}$ and self-adjointness forces $J_{ij}$ itself to vanish there. This proof includes coincident and opposite labels.

Induct on the depth. The operator identity now holds on every reachable vector. Taking its compression with $P_i$ gives $P_iP_jP_i=(1+C_{ij})P_i/2$ on this span, proving the transition probability after every prefix. This proves both rank bounds since a real Gram relation among the $X_i$ holds as an actual real linear relation in the Hilbert space. For $d=1$, write $X_i=z_i X$ for a common unit $X$. Fairness gives $X\perp g$ and involutivity gives $R_iX=\bar z_i g$. The whole reachable system is two-dimensional with each outcome rank one, so the pair table already gives every transition.

## 3. Sharpness and the cost of degeneracy

For any integer $d\ge2$ use a $d$-dimensional one-particle space with orthonormal coordinates. Take the $d$ coordinate exterior fields as reflections. The signed transition matrix has real rank $d$, and the complex first span has dimension $d$. The vacuum is fair. These tests have the memoryless law by the Clifford relations. Now negate the exchange between the top basis state and the basis state missing index one, just for question one. The changed reflection is still a self-adjoint involution. Nothing changes through $d$ answers. In the return schedule in [MARKOV-DEPTH, section 4](MARKOV-DEPTH.md#4-a-clock-that-fails-exactly-one-question-later), use all coordinates once with index one in the last pair, then repeat the penultimate question. The determinant has modulus one and the two final creation phases differ by a sign. The surplus for any specified return record is $2/4^d$. This proves sharpness for both ranks with just $d$ available questions, excluding their complements from the count.

**Stationary application.** For $C(t)=\sum_{i=1}^k p_i\cos(\omega_i t)$ with finitely many distinct positive frequencies, $r=2k$. Thus the sharp bound **without** simplicity of the occupied level is $2k+1$, even if we only allow stationary orbits. For the lower example, use the exterior construction on the $2k$ signed frequencies $\pm\omega_i$ with weights $p_i/2$. The vacuum is stationary but many other states have its energy. Move just the energy of the top vector by a nonzero $\delta$ compatible with any prescribed period. The first $2k$ answers are unchanged. The nonzero surplus at the next depth follows from the same Vandermonde and phase calculation in [equation (7)](MARKOV-DEPTH.md#4-a-clock-that-fails-exactly-one-question-later). This also gives a lower bound for systems in which mixed preparations are allowed. The bound does not require the reference to be a ground state.

With a simple occupied level, depth four rules out the two-sign mass of each atom. The complex rank then drops to $k$ and the bound becomes $k+1$ for $k\ge3$. The two smaller cases are proved in [MARKOV-DEPTH](MARKOV-DEPTH.md). This identifies exactly which part of that reduction comes from the energy hypothesis. The same $2k+1$ **settings** in [MARKOV-SETTINGS](MARKOV-SETTINGS.md) work for the longer $2k+1$ **depth** test too, by its first two sections. Its shortened schedule count uses pure signs and should not be transferred to the degenerate case.

## 4. Formal scope and relation to previous results

The following are Lean theorems about actual Hilbert-space operators and probabilities. In the files the most recent label is the head of the list.

| Step | Formal source |
|---|---|
| Outcome projections from reflections | [CliffTest](ModularTime/CliffTest.lean) |
| Exact three-step residual and both signs | [CliffRepeat](ModularTime/CliffRepeat.lean) |
| Joint law implies the truncated algebra, and the full algebra gives the joint law | [CliffLaw](ModularTime/CliffLaw.lean) |
| One more layer for a real filter null relation | [CliffFilter](ModularTime/CliffFilter.lean) |
| Alternating reduction and basis extension | [CliffPush](ModularTime/CliffPush.lean), [CliffBasis](ModularTime/CliffBasis.lean), [CliffDepth](ModularTime/CliffDepth.lean) |
| Dependent pair and universal cutoff with a bound on complex rank | [CliffParallel](ModularTime/CliffParallel.lean), [CliffComplete.certify](ModularTime/CliffComplete.lean) |
| Real Gram certificate supplied by the prediction | [CliffGram](ModularTime/CliffGram.lean), [CliffReal.from_predictions](ModularTime/CliffReal.lean) |

Both cutoff theorems use $n+3$ with the respective rank at most $n+2$. There is no density or independent-pair hypothesis. [The stationary specialization](MARKOV-DEPTH.md#6-formal-upper-bounds) also has a direct Lean proof for the cosine law, including the two small cases. The elementary separate depth-two claim for $d=1$, explicit lower models and irrational interpolation are distinct arguments.

[Temporal correlations](https://arxiv.org/abs/1302.6223), [finite machine equivalence](https://arxiv.org/abs/1811.07722) and [projection transition probabilities](https://arxiv.org/abs/2110.12754) are established fields. The candidate result here is the sharp dependence on the dimension of the first vectors rather than the size of the apparatus, for this one family of transition laws. It does not apply a generic finite-machine bound to an assumed small device. The lower examples can have dimension exponential in the rank.

