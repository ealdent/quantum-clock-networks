# Which orders does a clock reveal?

**The assumptions about the laboratories decide the answer.** With a sufficiently rich set of physical controls, an unaffected clock cannot add a single order constraint. Remove a specific control from each of $n-1$ labs and even one binary clock can make a previously invisible total order readable. With a larger clock, changing only the reader can make **any** of the $n!$ orders look uniquely necessary, in one and the same stationary family.

These are results about compatible explanations of experimental probabilities. A physical theory in which an observer can make choices inside one universe is stronger. This distinction matters even when every setting is represented by a local term of a time-independent Hamiltonian.

## 1. A criterion independent of the clock

Fix a finite set of labs. Each has a setting $x_i$ and a report $Y_i$. Contexts specify which physical laws may be compared. There is no ordering of the labs, no sequence of uses, no time variable, no ready state, and no assumption of a causal circuit. We assume **modularity** by specifying which single-lab changes can actually be made with the other settings fixed. This is extra physical input. A correlation with a random setting register alone would not establish modularity.

A common reader supplies a label $C$ available when comparing the reports of any nonempty group. Equivalently, a copy of the same label is present at every site. The label may be a clock reading, a relative phase, or a control in which the label has no temporal interpretation. Its distribution must be invariant under the setting changes tested, including any calibration contexts specified below. We call this **neutrality**. All outcomes count. No trials are discarded.

Changing just $x_i$ gives two laws $P,Q$. For $i\notin S$, write $R(i,S)$ if some such pair differs on $Y_S$ and $F(i,S)$ if some pair differs on $(C,Y_S)$. The empty target tests the label alone, so neutrality gives $\neg F(i,\varnothing)$. Marginalization gives $R\subseteq F$. Define an explanation of either set of responses by an injective rank $r$ on the labs:

$$
E(i,S)\quad\Longrightarrow\quad \exists j\in S:\ r(i)<r(j).
\tag{1}
$$

The ranks are **outputs to be searched for**, with all permutations, multiple answers and no answer allowed. A collective effect on a pair of fair bits can change only their parity. It would be wrong to force the source ahead of both recipients. Equation (1) is equivalent to the reports on every initial segment being independent of all settings outside that segment, provided settings can be changed one at a time. To see this, change each outside setting in turn. Conversely any violation of (1) changes a marginal on a preceding segment. The chain rule for probabilities then gives a sequential *representation* in that order, with arbitrary normalized choices on zero-probability prefixes. This does not establish the mechanism. The [earlier analysis of joint effects, §§2–4](../../../studies/temporal-dimension/Temporal_Dimension.tex) gives the underlying criterion.

We ask what changes in the set of valid rankings when $R$ is replaced by $F$. This tests an order independently of any timestamp printed on $C$.

## 2. Can an investigator expose a hidden link?

Take a subset $D$ of laboratories. Call a target in $D$ testable if an independent physical bias can favor either value of its binary report $Y_j\in\{-1,1\}$. More precisely, for $T=S\cap D$, $m=|T|$, assume the comparison can also be performed with the same local biases on both sides, for every sign vector $a\in\{-1,1\}^T$. The new joint distribution is proportional to

$$
P(c,y)\prod_{j\in T}(1+t a_j y_j),\qquad 0<t<1,
\tag{2}
$$

and likewise for $Q$. The same rule must hold wherever it is used, including coordinated biases on disjoint targets. We can equivalently test all the targets in one step starting in any admitted context. Cases with $t=1$ are valid if zero-weight queries are omitted. At finite temperature a commuting local field on each report implements (2) exactly by choosing $\tanh(\beta h)=t$. No external timing protocol enters this comparison.

**This is a substantive restriction on the intervention family.** It is a comparison of complete normalized preparations. Computing a biased statistic on old data, conditioning on lucky trials, or operating on an isolated subsystem of one fixed state is not permission to assume (2) physically. If a real experiment cannot perform these replacements, the following bound on *physical* clock changes need not apply.

### Theorem A · Sharp recovery under arbitrarily weak local biases

Suppose $P,Q$ agree on $Y_T$, and let $B$ denote everything retained, here $(C,Y_{S\setminus D})$. Set $\Delta=\operatorname{TV}(P_{Y_T B},Q_{Y_T B})$, where total variation is half the sum of absolute differences. For the normalized queries (2), write $P^a,Q^a$ for the two resulting laws and $z_a$ for the common normalizing factor divided by $2^m$. Then

$$
\max_a\operatorname{TV}(P^a_B,Q^a_B)
\ \ge\ \sum_a z_a\operatorname{TV}(P^a_B,Q^a_B)
\ \ge\ t^m\Delta .
\tag{3}
$$

Thus any response involving the testable reports remains detectable in some context with those reports omitted. The exponential dependence is exact. It can make the distinction experimentally expensive.

*Proof.* The matrix $K(a,y)=2^{-m}\prod_j(1+t a_j y_j)$ is the tensor product of $m$ binary matrices with diagonal $(1+t)/2$ and off-diagonal $(1-t)/2$. It is column stochastic, so $\sum_a z_a=1$. For each fixed $b$, multiply the signed vector $d_b(y)=P(y,b)-Q(y,b)$ by $K$. The result at $a$ is $z_a(P^a(b)-Q^a(b))$. Each two-by-two inverse has absolute column sum $1/t$. The inverse on all bits therefore has induced $\ell_1$ norm $t^{-m}$. Apply this to each vector and sum. The same proof works with subnormalized quantum states of $B$ using the trace norm and its triangle inequality, provided (2) holds for the operator-valued blocks. The operators need not commute with each other.

*Sharpness.* For $m\ge1$ and $c=\pm1$ let

$$
P_\pm(y,c)=2^{-(m+1)}(1\pm\delta c\prod_j y_j),\qquad 0<\delta<1.
$$

Without a bias the clock is fair and $Y_T$ is uniform. The two joint laws are $\delta$ apart. Every biased clock comparison is exactly $\delta t^m$ apart because the parity changes sign under every coordinate flip. For $m=2$, $\delta=1/2$ and $t=1/5$, a joint difference of $50$ percentage points can leave just $2$ points on the clock. These are counterexamples to extending neutrality to all the new controls, as they must be.

**Noise and imperfect controls.** If the two $Y_T$ marginals are at distance $\nu$, write $z_a,z'_a$ for their query weights. By the triangle inequality and contraction of the marginals under $K$,

$$
t^m\Delta\le \nu+\sum_a \frac{z_a+z'_a}{2}
   \operatorname{TV}(P^a_B,Q^a_B).
\tag{4}
$$

Indeed $zP-z'Q=(z+z')(P-Q)/2+(z-z')(P+Q)/2$. If each realized query law is within $\xi$ of its specified biased law, and each measured pair differs by at most $\epsilon$, then $\Delta\le(\nu+\epsilon+2\xi)/t^m$. This is a population statement. Sampling uncertainty has to be added separately. For unequal strengths use $\prod_j t_j$. With more than two symbols, any column-stochastic, invertible query matrix works with $1/\|K^{-1}\|_1$ in place of $t^m$. For example a mixture of identity and full uniform noise is invertible at every positive identity weight.

### Theorem B · Exactly where measurement can change an order

Let $\mathcal L(E)$ be the ranks satisfying (1) and let $F_{\bar D}$ keep only those effects whose **entire target group** lies outside $D$. Under the preceding physical assumptions,

$$
\boxed{\mathcal L(F)=\mathcal L(R)\cap\mathcal L(F_{\bar D}).}
\tag{5}
$$

In particular:

1. If all receivers are testable and the clock stays neutral, $F=R$. The clock can add **no** order constraint.
2. If ordinary reports have no cross-laboratory responses and at least one ranking is possible, any testable site can be first. A unique ranking on $n$ labs requires at least $n-1$ labs outside $D$.
3. This holds even if no individual report changes and the entire evidence is encoded in high-order correlations.

*Proof.* The forward inclusion follows by restriction. Given any $F(i,S)$ absent from $R$, choose a witnessing pair. The laws on $Y_S$ agree, hence so do those on $Y_T$. Equation (3) yields $F(i,S\setminus D)$ in an admitted bias context. If the remaining set is empty this violates neutrality. Otherwise any ordering satisfying the right side places a member of that smaller target after $i$. This proves (5). When $R$ is empty, moving a site in $D$ to the front preserves every constraint in $F_{\bar D}$. Two different such sites would allow different rankings. This argument does not assume that every response has a single recipient.

**An alternative test with one preparation.** If its label distribution stays equal to $\mu$ under *all* the biases, applying the same inverse to $P(c,y)-\mu(c)P(y)$ proves independence between the clock and all those reports. With maximum error $\epsilon$ the corresponding distance is at most $\epsilon/t^m$. Only neutrality of the measured label is needed. To conclude independence from an unmeasured quantum system one needs operator-level neutrality or a sufficiently rich set of probes.

### What would falsify the explanation?

Suppose an experiment claims a clock-only response of size $\Delta$, and its target reports are physically biasable according to (2). With all targets covered, at least one choice of fields must change the clock statistics by the amount in (3), subject to (4). If the experiment excludes that much change, at least one of its physical identifications is wrong. Possibilities include an inaccurate bias law, an ordinary response, changed preparation rules, or hidden outcome selection. Failure of the bound would not by itself establish a new law of time.

## 3. A positive result with the minimum asymmetry

Here is an exact example saturating the $n-1$ requirement. It separates producing an accessible ordering from producing time. For each of $n\ge2$ labs use signs $U_i,V_i$, for a neutral clock use a sign $C$. Begin with **any** loop-free directed graph $G$ (opposite arrows and longer cycles allowed). Write $m$ for its number of arrows, take $0<\lambda<1/\max(1,m)$, and assign the joint weight

$$
P_0(u,v,c)=2^{-(2n+1)}
    \left[1+\lambda c\sum_{(i,j)\in G} u_i v_j\right].
\tag{6}
$$

Each site may vary its own field on $U_i$, multiplying its weight by $1+r x_i u_i$, with $0<r<1$ and $x_i=\pm1$. These are independent changes of commuting terms in one stationary law. The reference Hamiltonian at inverse temperature one is $-\log P_0$ and the added terms are $-\log(1+r x_i U_i)$. All weights are positive, and summing over $c$ shows that the displayed weights after multiplication are already normalized. This is an engineered correlation energy, generally involving many sites. There is no claim of a dynamical signal travelling across them.

The actual local reports are $Y_i=V_i$. Summing over all $u$ gives

$$
P_x(v,c)=2^{-(n+1)}\left[1+\lambda r c\sum_{(i,j)\in G} x_i v_j\right].
\tag{7}
$$

Every ordinary report group is uniform, and so is the clock alone. Nevertheless

$$
\mathbb E_x[C V_j]=\lambda r\sum_{i:(i,j)\in G} x_i.
$$

Reversing one switch changes precisely the indicated correlations. Each group responds to a single source exactly when it contains an out-neighbor of that source. The prediction for a held-out simultaneous switch change is the sum of the separately measured changes. A directed spanning path forces a unique ranking. A directed cycle leaves none. For a path allow the first vertex's $V$ to be biased by any factor of form (2). It never appears in the sum. This merely changes its own distribution, preserves neutrality and ordinary cross-lab silence, and makes precisely **one** lab testable. Biasing the second vertex instead makes the clock sensitive to the first switch as predicted by (3). The missing controls carry the asymmetry.

There are four physically distinct comparisons.

| Realization | Ordinary reports | With clock available |
|---|---|---|
| Disconnect the correlating term by setting $\lambda=0$ | Uniform | No constraint |
| Retain the term, hide the clock or replace its report by an independent fair bit | Uniform | No accessible constraint |
| Retain the term, expose the clock | Uniform | Exactly the imposed graph constraints |
| Drop the clock and replace $c$ in the interaction by the constant $+1$ | Same graph responses now in the reports themselves | Clock unnecessary |

The last row is a **different law** and demonstrates non-necessity of a distinguished clock for the order test (1) within stationary models. The same hidden and exposed preparations in the middle rows distinguish access from intervention. Equation (6) explicitly stores $G$ in its coupling. It neither generates $G$ nor establishes a temporal origin. Section 4 removes even the choice of a single graph from the source.

The sign may be implemented as the relative phase basis $(|01\rangle\pm|10\rangle)/\sqrt 2$ in a pair with equal energy gaps. It lives at one total energy. A half-turn of one hand exchanges the labels. This supplies a calibratable two-tick symmetry. The same algebra works for a classical key, so this test cannot certify a quantum origin. A diagonal copy of the sign can be duplicated at all labs with exact equality constraints in the chosen sector.

## 4. One fixed family can support every order

How much freedom does the reader need to choose any apparent chronology? The answer below counts real linear degrees of freedom, without assuming the reader itself has a temporal sequence of operations.

Let $\rho_x(v)$ be the subnormalized state of a clock for each tuple of local reports, with total trace one after summing over $v$. The full clock marginal is independent of the switch choices. A binary readout has effects $(I\pm A)/2$ with a Hermitian contraction $A$ in a real linear space $\mathcal A$. Admit its entire unit ball. A two-tick relative phase readout is a physical example. Take complementary energy bands with multiplicities $p,q$ in **one total-energy shell** of dimension $d=p+q$. A local half-turn $J=\mathrm{diag}(I_p,-I_q)$ interchanges the answers when $JAJ=-A$. Then

$$
A=\begin{pmatrix}0&B\\B^\dagger&0\end{pmatrix},
\qquad \dim_{\mathbb R}\mathcal A=2pq .
$$

These effects commute with the total free energy. The half-turn is a calibration operation, not a time origin or a temporal evolution postulate. The shell can use two energy values of one system and matching complementary energies of its partner. Arbitrary extra conserved restrictions could shrink the attainable ball. Sharp projectors alone do not give this ball.

### Theorem C · Sharp dimension needed to select any unique order

For $n\ge2$ labs, suppose for every permutation there is one fixed detector, used across all settings, making precisely that permutation legal in (1). Joint effects visible only to groups are allowed. Then

$$
\boxed{\dim_{\mathbb R}\mathcal A\ge 1+\binom n2 .}
\tag{8}
$$

This is attainable with the preceding relative phase measurements whenever $2pq\ge1+\binom n2$. In particular, three labs need four real contrast coordinates, which a three-dimensional shell supplies. Two dimensions cannot suffice with this two-tick covariance.

**Lower bound.** First, ignoring the clock must leave no cross-lab responses. Any ordinary response survives every detector, and would contradict some permutation putting its source last. Thus for a given source and target group, each atomic response difference is a linear functional of $A$ (the identity term cancels). Some functional is nonzero whenever an effect is present.

Start with the identity order $0,1,\ldots,n-1$. For $i=1,\ldots,n-1$, move $i$ to the front one adjacent exchange at a time. It crosses $j=0,1,\ldots,i-1$ in that order. The round starts with the smaller labels reversed. For three labs the path is $012,102,120,210$. For each visited permutation take its unique-order detector.

At each exchange the new detector must violate the immediately preceding order. A witnessing effect must have source $i$, target group containing $j$, and every target among $\{j,\ldots,i-1\}$. These statements follow by inspecting which comparisons changed. Crucially, **all** those targets preceded $i$ in **every** earlier permutation in the sweep. Hence the new witness vanishes on every earlier detector. For the initial order choose any of its nonzero witnesses, which exists by uniqueness. This gives a triangular evaluation matrix with nonzero diagonal, proving independence of the $1+\binom n2$ detectors. The sweep enumerates candidate explanations in a proof. It imposes no order on the experiment.

**Attainment.** Take $1+\binom n2$ orthonormal Hermitian contrast coordinates $B_0,B_{\{i,j\}}$ in the allowed space with inner product $\mathrm{tr}(AB)$. Use the same local switches $u$ and ordinary reports $v$ as in (6), all uniform before applying the fields. Give the clock the conditional state

$$
\sigma_{uv}=\frac{I_d}{d}+
 \gamma\sum_{i\ne j}u_i v_j
 \big[B_0+\mathrm{sgn}(j-i)B_{\{i,j\}}\big].
\tag{9}
$$

Here $0<\gamma<1/(2dn(n-1))$ guarantees positivity by the triangle inequality. The matrices are traceless in the odd subspace. The arbitrary lab names merely fix the sign convention for each pair. A relabeling permutes the coordinates and can reverse their signs. No total order was selected by the experiment. With extra degeneracy a literal symmetry implementation uses one plus-band basis vector and one minus-band vector per real coordinate, with signed permutations of those vectors. The minimum-size construction need not implement every relabeling by unitary conjugation.

For desired rank $r_*$ set $s_{ij}=1$ when $i<j$ and $r_*(i)<r_*(j)$, otherwise $s_{ij}=-1$ for $i<j$. Take

$$
 A_{r_*}=\frac{B_0+\sum_{i<j}s_{ij}B_{\{i,j\}}}
 {\sqrt{1+\binom n2}}.
$$

Its operator norm is at most its Hilbert–Schmidt norm one. Applying the fields and summing over $u$ replaces $u_i$ by $r x_i$. Taking the trace with the detector produces (7) with every **forward** pair present, each at coefficient $2\gamma r/\sqrt{1+\binom n2}$, and every backward pair zero. The quantum marginal is exactly $I_d/d$ for all settings. In contrast, $A=B_0$ shows every pair in both directions. No ranking works. All outcomes count, even for this incompatible detector.

Equation (9) is realized by one block-diagonal stationary source with switch-dependent local fields. The state commutes with the additive free energy. It can also be assigned a single Gibbs rule in the shell with block energies $-\log\sigma_{uv}$ and the local $U$ fields. The readers need not commute with the latter **interacting** energy. Invoking a separate free-energy readout, or restricting to the shell as the physical constraint, is essential. This is a controlled family of preparations and tests. It does not derive an internal switching protocol.

**Interpretation.** The same family passes a perfect *unique* order test for every desired ranking. The choice of reader contains the choice of ranking. An investigator choosing a preferred reader on those data alone would be choosing a conclusion. The next two results quantify how far the ambiguity goes.

### Corollaries to Theorem C

- **Minimum shell size.** For fixed $d$ the maximum $2pq$ is $\lfloor d^2/2\rfloor$. It is smaller than $1+\binom n2$ at $d=n-1$ and sufficient at $d=n$ for every $n\ge2$. Thus the minimum shell dimension for selecting every unique order is **exactly $n$**. The minimum number of real coordinates and the minimum Hilbert-space dimension are different resources.
- **Precision matters.** Start the same sweep at any requested permutation by renaming sites. The $\binom n2$ fresh witness functionals are independent and all vanish on every contrast compatible with the starting permutation. Thus each compatible linear subspace has codimension at least $\binom n2$. At minimum real dimension it is just one line. In a family that can realize all permutations, compatible detectors have zero volume under continuous full-dimensional perturbations. Noise here concerns detector choice, not finite sampling.
- **A generic reader sees all conflicts.** Put any site $i$ first and $j$ second. Ruling out their interchange requires the singleton effect $i\to j$. Hence every directed pair occurs somewhere. The null sets of finitely many nonzero linear witnesses cannot cover a real ball. Almost every detector in that ball exposes every pair in both directions.
- **Finite error test.** Measure the square evaluation matrix along the insertion sweep, including all purported zeros. A nonsingular measured matrix certifies the lower bound whenever the operator norm of its error is strictly below the measured smallest singular value. This follows by evaluating both matrices on a candidate unit null vector. Per-entry errors at most $\epsilon$ give operator error at most $(1+\binom n2)\epsilon$. Exact uniqueness cannot be certified by simply declaring statistically small responses zero.

### Theorem D · Selecting arbitrary collective effects

A stronger demand is the ability to select **each** of the $M=n(2^{n-1}-1)$ elementary patterns separately. A pattern $(i,S)$ has $S\ne\varnothing$ and $i\notin S$. Only source $i$ has effects, on exactly the groups containing $S$. This includes pure parity responses invisible to all proper subgroups. The sharp dimension is then $M$.

Indeed for each elementary pattern select a witness on its smallest target. A witness for $(i,S)$ vanishes on a reader for $(j,T)$ unless $i=j$ and $T\subseteq S$. Sorting by cardinality proves triangular independence. For sufficiency allocate an orthonormal odd operator $B_{i,S}$ to each pattern. In (9) replace the perturbation by

$$
\gamma\sum_{i,S} u_i \left(\prod_{j\in S}v_j\right)B_{i,S},
\quad 0<\gamma<1/(d M).
$$

The clock is neutral as each product contains at least one fair bit. An observable proportional to any nonempty sum of the $B_{i,S}$ selects exactly those responses and their target supersets. To verify this, summing over missing bits kills each absent monomial. Distinct surviving sign monomials are orthogonal under uniform averaging, so they cannot cancel identically. The zero contrast gives the empty pattern. This exhausts every upward-closed collection of group effects.

### Theorem E · One passive binary diagnostic suffices

This statement concerns a fixed family, without requiring the ability to choose every order. Suppose the allowed centered binary contrasts form the unit ball of a finite-dimensional real normed space. For each of $m$ chosen nonzero signed atomic responses, let $f_j$ be its linear clock-dependent contrast and $b_j$ the unchanged baseline. Let $d_j=\max_{\|A\|\le1}|f_j(A)|>0$. For any positive weights summing to one there is a **single** detector with

$$
 |b_j+f_j(A)|\ge w_j d_j\qquad (1\le j\le m).
$$

This is a direct application of [Ball's symmetric plank theorem, Theorem 2](https://arxiv.org/pdf/math/9201218), with unit functionals $f_j/d_j$ and centers $-b_j/d_j$. For a binary measurement on subnormalized data difference $D$, the plus atom has $b=\mathrm{tr}(D)/2$ and $f(A)=\mathrm{tr}(AD)/2$. A baseline difference is always detectable by ignoring the clock. Choose one witness per possible extra group response, a finite list even if the settings form a continuum. Uniform weights retain at least $1/m$ of the best individual contrast on each chosen witness. Exact simultaneous visibility also follows by avoiding finitely many proper hyperplanes.

Consequently the legal orders under this single diagnostic are exactly the **intersection** of the legal orders over all admitted detectors. If that intersection is empty, some single detector already exposes the obstruction. One binary label means one fixed readout repeated across settings and trials. It does not mean that one sample reveals a chronology. Nor does it require that the diagnostic be a pre-existing redundant record. A nonconvex restriction such as a menu of two incompatible projective bases can invalidate the assertion.

## 5. The reader can be entirely classical

In (9) use $k=1+\binom n2$ independent fair signs $b_0,b_{ij}$ in place of the contrast coordinates. Give $(u,v,b)$ its uniform probability multiplied by

$$
1+\gamma\sum_{i\ne j} u_i v_j [b_0+\mathrm{sgn}(j-i)b_{\{i,j\}}],
\qquad 0<\gamma<1/[2n(n-1)].
$$

This has the same positivity, neutrality and local field properties. For a ranking read the majority sign of $b_0+\sum_{i<j}s_{ij}b_{ij}$. For ties use an extra independent fair sign, stored with the others. The correlation of the reported sign with each **signed** input sign equals the same positive number $\mathbb E|\sum_{\ell=1}^k b_\ell|/k$ by symmetry and summing the $k$ correlations. Consequently all reverse effects vanish and all forward ones survive. The entire fine register can be perfectly copied into as many fragments as desired, and conserved. Each coarse reading is then a deterministic function of every fragment. Reading $b_0$ alone reveals all the contradictions.

This example shows why [selection of a finest shared record](../selection/README.md) does not force a preferred order. The different binary readings are coarse groupings of the same classical register. They are not incompatible rank-one measurements of the complete register. They use extra space, so this construction does not challenge the calibrated quantum dimension count.

## 6. A joint example with an actual graph clock

Use the [symmetric graph construction, §§3–5](../recording/README.md) on a ring with even $N$. In the normalized ground projector the conserved pointer $M$ is uniform. The conditional position law is $K(x|m)=R_{xm}^2/b$, with $R=(L+sI)^{-1}$ and the square taken entry by entry. Put $c(m)=(-1)^m$, the alternating coloring. This needs no origin or direction beyond an exchange of the two colors. Use (6) with this sign and the stationary conditional clock state for each $m$. Equivalently, work in the graph ground space and use the positive diagonal weights in $M,u,v$ from (6) and the same local fields. Every term commutes with the graph Hamiltonian. The clock marginal stays the original ground projector: summing over $v$ always cancels the added correlation. Changing a switch changes one local field and leaves the record optimum and the retrieved graph unchanged. The physical ground sector and its permitted settings are shared across all these tests.

Compare observations in this single stationary law.

- With the pointer, (7) holds exactly for the parity of $M$.
- With **position only** in place of the pointer, the same correlations are attenuated by $\kappa=\sum_x(-1)^x K(x|0)$. Translation symmetry makes parity an eigenvector. Positive definiteness of $K$ gives $\kappa>0$, so the exact order constraints are identical. This is an ordinary position readout. It need not commute with the interacting Hamiltonian. Pinching a joint effect into energy blocks preserves statistics on this sector, but may make the measurement nonlocal.
- With the clock ignored, all these cross-responses vanish. With the same graph and $\lambda=0$ **in (6)**, even full clock access adds none.

At $N=6,s=1$ the column of $R$ is $(18,7,3,2,3,7)/40$. Hence $\kappa=(324-49+9-4+9-49)/444=20/37$. The optimal position guess is $27/37$. All graph edges can be reconstructed in the assumed optimal model. The apparent lab order can be any chosen directed path, or even an incompatible cycle, with **the same** clock statistics. This is a simultaneous test of graph recovery, record agreement and response identification. No order of the clock symbols is used to generate the lab ranking. The graph and the response coefficients remain different physical inputs.

## 7. Where the conclusion stops

**Passive access.** On a fixed family of states every measurement statistic is already a linear functional of that family. If a reader is described by a fixed channel $\mathcal M$ and a test $E$, then $\mathrm{tr}(E\mathcal M(\rho_x))=\mathrm{tr}(\mathcal M^*(E)\rho_x)$. The creation of a witness outside the original allowed tests is possible only if the apparatus enlarges access. This equivalence does not say the pulled-back test is local, conserving or implementable with the original resources.

**Active interaction.** Changing an interaction term can create new physical correlations. Equations (6)–(9) make the intervention convention explicit. They grant access to alternative stationary preparations. For an isolated trace-preserving operation on one part of a fixed state, even the joint marginal on the rest, clock included, is invariant. This follows from the adjoint preserving identity. Neither comparison derives an internally usable action out of stationarity. Biasing a field and evaluating a different equilibrium is stronger than acting locally on a fixed state.

**Quantum vs classical.** The fixed contrast dimension theorem concerns detectors whose answers exchange under a two-element symmetry. It presupposes neither an external continuous time nor genuine clock dynamics. The response constructions also admit ordinary classical explanations. In particular they establish no violation of a causal inequality, no metric duration and no objective passage of time.

## 8. Evidence and prior work

- [Response.lean](Response.lean) proves the inverse inequality for an arbitrary list of flips, parity saturation, extraction of a nonzero reduced contrast, the order intersection, the neutrality obstruction and the $n-1$ count. Its interface explicitly assumes the normalized query law for physical biases. It does not prove that a particular Hamiltonian realizes that law.
- [Capacity.lean](Capacity.lean) proves the linear dimension arguments, the insertion ranks and fresh-witness combinatorics, and the forward-pair sign rule. Extracting the linear functionals from the physical model, counting the sweep, and realizing the quantum matrices are written arguments. The plank theorem is imported as a published result in the text only.
- [check.py](check.py) reconstructs the small laws independently with rational arithmetic, including all group marginals and all candidate rankings in the three-lab example. It checks the classical majority and quantum constructions separately, the graph link, the calibration cost, and the combinatorics on larger sweeps.
- Established context includes [finite-dimensional causal discovery](https://arxiv.org/abs/2012.01731), [operationally different measurement models for finite clocks](https://arxiv.org/abs/2308.10967), [interventions under changes of clock](https://arxiv.org/abs/2603.08845) and [undirected tensor networks and signalling, preprint](https://arxiv.org/abs/2603.12283). The use of field replacements is related to [our earlier equilibrium analysis](../../../studies/temporal-dimension/equilibrium.tex). The tensor inverse and parity mechanism are elementary noise inversion. These comparisons do not establish priority.

## 9. How many alternatives fit in one clock?

The dimension theorem gives a way to test the classical alternative, even though classical imitation with larger registers succeeds. Set $k=1+\binom n2$. The minimum sizes below apply to **selecting every unique ranking**, with the same setting and report family across all readouts, and two possible reader answers. They are lower bounds on the accessible clock, without an uncharged side channel. Other systems in the model are not being counted.

| Allowed binary contrasts | Real coordinates visible to a difference with zero total mass | Minimum size |
|---|---:|---:|
| Classical register, stochastic tests | $d-1$ | $k+1$ symbols |
| Classical register, tests odd under a fixed involution | At most $\lfloor d/2\rfloor$ | $2k$ symbols |
| Quantum clock, unrestricted binary tests | $d^2-1$ | $\lceil\sqrt{k+1}\rceil$ levels |
| Quantum clock, two-tick covariance in one shell | At most $\lfloor d^2/2\rfloor$ | $n$ levels |

**Proof.** A constant contrast vanishes on all the response differences in the sweep. Quotienting it out gives the first and third counts. For a classical involution, each transposition contributes one free value with its opposite, and every fixed point contributes zero. In all four cases choose $k$ orthonormal traceless directions (diagonal for classical systems) and scale the perturbation and contrasts as in (9). This proves sufficiency. A classical stochastic test may use private randomness. The deterministic fine-record version in §5 is larger.

**One two-dimensional contrast space.** At most $n$ different unique rankings are possible when every crossing effect is linear in two centered real coordinates and the ordinary reports are silent. This covers a single nondegenerate two-tick qubit with odd tests. To see why, a last site must have no outgoing group effect. If some site is silent for the entire space, any compatible ranking can move it to the end. Every unique ranking therefore ends there. Remove it and all targets containing it, and repeat. Any unique ranking restricts to a unique remaining ranking since any other one could be extended by appending the removed sites. If no sites remain there is at most one possibility. Otherwise each candidate last site has at least one nonzero functional which must vanish on the selected contrast. Its kernel is a line, and every nonzero point on that line induces the very same effect pattern. Zero selects no unique ranking for $n\ge2$. Hence there are at most as many distinct rankings as remaining sites.

For attainment use only the edges of a directed $n$-cycle. Associate each edge with a different linear functional on the plane, no two proportional. Use the corresponding odd matrices as coefficients of $u_i v_j$ in (9), shrinking the common scale to retain positivity. On each kernel line one edge disappears and all others survive. The resulting path has a unique ranking. Generic directions give the cycle. Thus even the smallest two-tick clock permits exactly $n$ different unique answers in a suitable family.

## 10. A test for a hidden copy of a clock

The previous count interacts with the [hidden fragment bound in the selection study, §4](../selection/README.md). A perfect copy of one fixed, fully resolving basis on an inaccessible fragment makes the remaining clock behave like a classical register of the same size for every detector. Hence the smaller quantum realization of all rankings is **incompatible** with such a copy whenever $d<k+1$. This requires one basis across the family. It does not apply to a copy of the final binary answer made separately for each detector.

There is a quantitative version. Suppose the clock has $d$ levels and an inaccessible fragment can predict a fixed rank-one basis with error at most $e\le 1-1/d$ in every preparation tested. Denote the maximum trace distance from dephasing by

$$
F_d(e)=\frac{a e+\sqrt{a^2 e^2+4e(1-e)}}{2},\qquad a=(d-2)/(d-1).
$$

Choose $m\ge d$ setting comparisons (rows) and $m$ binary readers (columns). In each row use the same group event for all columns and compare the probability of this event **and** the plus answer. Assume the ordinary group event is unchanged in the two preparations. The resulting signed difference matrix is $W$. Dephasing the clock in the copied basis changes each entry by at most $2F_d(e)$. The dephased matrix is a product of the matrix of diagonal response differences and the matrix of diagonal detector probabilities. Every response row sums to zero, so the rank is at most $d-1$.

**Hidden-copy inequality.** If $|W_{ij}-\delta\,1_{i=j}|\le\xi$ throughout, then

$$
\boxed{\delta\le m\,[\xi+2F_d(e)].}
$$

Indeed the dephased matrix is singular. Normalize a null vector by setting its maximum absolute coordinate to one, and use the corresponding row of the difference from $\delta I$. The triangle inequality gives the result. The same conclusion holds with $\delta$ replaced by any verified lower bound on the smallest singular value, using the spectral norm bound. For a coarse copied measurement with ranks $r_\ell$, replace $d-1$ by $\sum_\ell r_\ell^2-1$ and use the number of outcomes in the visibility formula. The bound is one-sided. Passing it certifies neither a copy nor a classical mechanism.

In the three-dimensional example tested in [check.py](check.py), take rows $0\to1$, $1\to2$, $2\to0$ and columns $021$, $102$, $210$. Each row flips the indicated source from minus to plus with all other settings fixed to minus, and reports the event that the target and clock both give plus. The response matrix is exactly $I_3/72$. This excludes any perfect hidden copy of a full three-symbol basis. For $\xi=0$ it also requires $F_3(e)\ge 1/432$. The classical version has a larger alphabet, so it is consistent with the result. [Interference.lean](Interference.lean) proves the low-rank separation and two-error combination. The operator-to-rank reduction is a written proof.

This distinction pinpoints a way of **falsifying a specific classical-record model** rather than reading an apparent direction as evidence for time creation.
