# How many different sequences of questions must an optimal observer be able to ask?

**Candidate theorem.** Take the [experiment with matched products](HORIZON.md). Write $N$ for the number of answers before the last question, $m$ for the matched product order, $j=m-N$. Here assume **$1\le j<N$**. Count the distinct complete sequences of settings the observer uses on different branches, with the same sequence counted once even if the final decision differs. Then

$$
 \boxed{\quad \text{minimum number of setting sequences for exact optimum}=2^{N-1}.\quad}   \tag{1}
$$

This holds for an arbitrary adaptive policy. The first $N$ questions themselves can use all the earlier answers. Any two different answer histories giving the same sequence must be **global sign reversals**. Every history occurs with positive probability and has exactly the same probability in both devices. **All information for discrimination arrives in the last answer**, even though the previous answers are essential in deciding what to ask. These claims apply at exact optimum, with no dimension hypothesis. Section 4 gives a quantitative obstruction for smaller collections of sequences.

With the first $N$ settings fixed, (1) counts the required **distinct final settings**. A controller communicating with the last observer over a noiseless fixed-length classical link needs at least $N-1$ bits and can attain this minimum. This assumes that only the last setting is to be controlled by the message. The final decoder still has the transcript. With earlier feedback, counting sequences and counting final settings are different resources. Section 6 gives a construction using only **two** final settings. Neither bound counts arbitrary intermediate quantum operations, disallowed here.

## 1. An exact nonnegative decomposition

For each model use the underlying real Hilbert space. Work on their orthogonal sum with the unit input $g=(g_A,g_B)/\sqrt2$. Each letter is a common-label reflection $R_a=R_a^A\oplus R_a^B$ acting on this sum. Call a vector a word of length $s$ if obtained by applying $s$ such reflections to $g$. Write $V_s$ for the closed real span of words of length at most $s$ and put $V_{-1}=0$. The sign change between the two models enters **only** in the payoff. Given a sign decision on complete transcripts, at a node with prefix $h$ of length $N$ define $T_h=T_h^A\oplus(-T_h^B)$, with the same choice of $\pm I$ or $\pm R$ in both models before that extra minus sign. Thus
$$
 \langle x,T_h y\rangle=0\quad\text{if}\quad
 x\in V_s,\quad y\in V_t,\quad s+t+1\le m.                         \tag{2}
$$
For a constant last decision one can omit the $1$. This follows immediately from matched real moments by linearity and continuity.

For any prefix $h$ of length $k$, let $U_{k,r}(h)$ be the coefficient of $z^r$ when the $k$ selected factors $I+h_a z R_a$ act on $g$ in order, **without** the factors $1/2$. Here $h_a=\pm1$ is the answer at slot $a$, and the letter at that slot can depend on the preceding answers. Use zero outside $[0,k]$. The vectors $v_r=(2^{-N}U_{N,r}(h))_h$ in the direct sum over histories are orthogonal with squared norms $p_r=2^{-N}\binom Nr$ by the coefficient argument in [HORIZON](HORIZON.md#1-why-the-binomial-law-appears-even-with-feedback). Write $T=\bigoplus_h T_h$. The signed advantage is $D=\sum_{i,l}\langle v_i,T v_l\rangle$. Choosing the decision to be the sign of the difference of probabilities gives $D=\mathrm{TV}$.

For $i=j,\ldots,N$ set $w_i=\sqrt{p_i/p_{m-i}}$, $w_{N+1}=0$, $\Delta_i=w_i-w_{i+1}$. All $\Delta_i>0$ by the binomial ratio and $m>N$. Define
$$
 C_k=\sum_{i=j}^k(v_i/w_i-Tv_{m-i}),\qquad C_{j-1}=0.
$$
There is an **identity**
$$
                 2(B-D)=\sum_{k=j}^N \Delta_k\|C_k\|^2,              \tag{3}
$$
where $B=\sum_{i=j}^N\sqrt{p_i p_{m-i}}$. Indeed each diagonal square contributes $\sum_i w_i p_{m-i}=B$ after summing the weights. A cross term with indices $i,l$ contributes with weight $w_{\max(i,l)}/w_i$ multiplying $\langle v_i,Tv_{m-l}\rangle$. It vanishes for $i<l$ by (2), and the weight is exactly one otherwise. Rows and columns below $j$ are invisible by (2). This proves (3). It also proves the sharp upper bound in this regime independently of the matrix inequality.

At equality each $C_k=0$. Write $M_i=\binom Ni$. Taking successive differences in each history gives
$$
   U_{N,i}(h)=w_i T_h U_{N,m-i}(h),\qquad j\le i\le N.              \tag{4}
$$
In particular $U_{N,i}(h)\perp V_{i-1}$ by (2). The last question cannot have a constant decision, since then the right hand side for $i=j$ is orthogonal even to $V_j$, while its norm is $\sqrt{M_j}$ because $U_{N,N}$ is a signed word of unit norm.

## 2. Recovering orthogonality inside an adaptive experiment

A useful distinction is between orthogonality after averaging over answer strings, which always holds, and the property **at each prefix** forced by equality. For every $0\le k\le N$, every answer string of length $k$ and every $0\le r\le k$ with $r+N-k\ge j$,
$$
                         U_{k,r}\perp V_{r-1}.                      \tag{5}
$$
For the induction from $k$ to $k-1$, let $R$ be the question at the parent. The two child coefficients are
$$
                     U_{k-1,r}\ \pm\ R U_{k-1,r-1}.
$$
Taking sums proves (5) at the parent when $r+N-k\ge j$. For the missing lowest index, take the difference at degree $r+1$ and use $R V_{r-1}\subset V_r$ and $R^2=I$. This also proves that $R U_{k-1,r-1}\perp V_{r-1}$ whenever the child degree $r$ occurs in (5).

Consider two prefixes $h,h'$ of length $k$ that used the **same ordered settings** up to that point. Then for all indices of (5),
$$
 \langle U_{k,r}(h),U_{k,r}(h')\rangle
   =\sum_{\substack{S\subseteq [k]\\|S|=r}}\ \prod_{a\in S} h_a h'_a .            \tag{6}
$$
Indeed expand the two children at step $k$ using the common $R$. The mixed terms vanish because $R U_{k-1,r}$ is the difference at child degree $r+1$ divided by two, orthogonal to $V_r$. When $r=k$ the parent term vanishes already. The other two terms give the indicated sum over subsets excluding or including the last index, by induction. For $r=0$, the coefficient is always $g$. In particular every such coefficient has squared norm $\binom kr$.

This proof avoids assuming that the choice of a setting is independent of the answers that led to it. Expanding in Walsh characters across different adaptive paths without fixing their settings would lose that distinction.

## 3. Counting schedules and locating the information

For two prefixes of length $N$ using the same complete schedule, the top coefficients at $N$ are the same vector up to sign. Equation (4) with $i=j$ then forces their degree-$j$ vectors to agree up to sign too, since their last signs are nonconstant and their final setting is the same. Thus (6) has absolute value $M_j$. All its summands are equal. For any two slots choose $j-1$ other slots, possible since $1\le j<N$. Compare subsets obtained by adjoining one slot or the other. Then $h_a h'_a$ is independent of $a$, proving (1)'s lower bound.

For each $h$, every entry of the Gram matrix of its $U_{N,i}$ agrees between the two individual devices. For $i+l\le m$ this follows from the moments. For $i+l>m$ use (4) on **both** vectors within each device. The extra minus sign occurs twice and the new indices sum to $2m-i-l<m$. Thus the prefix law agrees. Orthogonality (5) and (6) give the common probability
$$
    p(h)=4^{-N}\Big(\big\|\sum_{i<j}U_{N,i}(h)\big\|^2+
                              \sum_{i=j}^N M_i\Big)>0.              \tag{7}
$$
The norm can be taken on the direct sum. For $j=1$ the law is exactly uniform. The schedule entropy is at least $N-1$ bits then. More generally, (7) puts a fraction $\Lambda=\sum_{i=j}^N p_i$ of the uniform law inside the actual distribution. By concavity of Shannon entropy the schedule entropy is at least $\Lambda(N-1)$ bits. Also the first $N-j+1$ answers have the uniform law by (5) and (6) at that depth and marginalizing the common law. This gives the independent lower bound $N-j$ bits.

The upper construction in [HORIZON, section 3](HORIZON.md#3-attainment-by-binary-projections) can use a representative with $h_1=+1$ from each pair $\{h,-h\}$. Under reversal, the normalized degree-$i$ vector acquires $(-1)^i$. The last exchange therefore contributes with the extra sign $(-1)^m$ for the reversed history in every paired degree, including the middle. Simply incorporate that sign into the decision. This realizes exactly $2^{N-1}$ schedules on the stated finite clocks. The count holds for randomized policies as a worst-case requirement by conditioning on the common random seed. At exact optimum almost every deterministic policy in the mixture must attain the optimum.

## 4. A uniform gap even with earlier feedback

A nonattainment statement in unbounded dimension would leave open whether a smaller menu can approach $B$ arbitrarily closely. It cannot. For $R$ different schedules define
$$
 \begin{aligned}
 a&=\binom{N-2}{j-1},\quad M=M_j,\quad
 \tau=\frac{a}{j M+\sqrt M+1},\\
 K&=4\cdot2^N\left[
        w_j^2/\Delta_j+
        w_{j+1}^2(1/\Delta_j+1/\Delta_{j+1})\right].
 \end{aligned}
$$
Then
$$
              B-\mathrm{TV}\ \ge\ \frac{\tau^2}{K}
                          \left(1-\frac{R}{2^{N-1}}\right)_+ .        \tag{8}
$$
No sharpness is claimed for this constant. In the case of a single schedule one can also use the [separate nonadaptive bound](HORIZON.md#5-a-strict-dimension-free-price-for-forbidding-feedback).

**Proof.** Measure sets of histories by the *uniform counting law*, irrespective of the physical probabilities. Define
$$
 e(h)=\sum_{i=j}^{j+1}\|U_{N,i}(h)-w_i T_h U_{N,m-i}(h)\|^2 .
$$
By (3), $E e\le K(B-\mathrm{TV})$. Indeed each summand averages to $2^N w_i^2\|C_i-C_{i-1}\|^2$. Call a history good if the conditional mean of $e$ at **every prefix**, including the empty and full prefix, is at most $\tau^2$. The first offending prefixes are disjoint as sets of extensions, so the bad fraction is at most $E e/\tau^2$.

Here is the error propagation used for a good history. Write $A_{k,r}$ for the norm of the projection of $U_{k,r}$ onto $V_{r-1}$. Whenever $[r,r+N-k]$ meets $\{j,j+1\}$,
$$
 A_{k,r}^2\le E(e\mid h_1,\ldots,h_k).
$$
At $N$ use (2). At a parent choose a degree $r$ or $r+1$ at the children still satisfying this interval condition, taking $r+1$ if needed. In the first case average the two projected vectors. In the second take their half-difference at degree $r+1$, then use $R V_{r-1}\subset V_r$. In either case the squared error is bounded by the mean of the two children's squared errors. The same half-difference argument bounds the projection of $R U_{k-1,r}$ onto $V_r$ by $\tau$ for a good parent whenever $r+1$ satisfies the child condition. This does not assume goodness of the sibling.

For two good histories with identical settings, (6) now has absolute error at most $2r\binom kr \tau$ when $[r,r+N-k]$ contains $j$. In the recurrence the two mixed inner products cost at most $2\tau\binom{k-1}{r-1}$ together, using the preceding projection estimate and the trivial norm bound by the number of terms. The remaining errors add. The asserted formula follows from Pascal's identity, starting at degree zero.

On good histories the last decision must be nonconstant by $\tau<1\le\sqrt M$ and (2). For two good histories with the same schedule the last degree-$j$ vectors are within $\tau$ of the same vector of norm $\sqrt M$ up to signs, using the top coefficient as in section 3. Their inner product has absolute value at least $M-2\sqrt M\,\tau-\tau^2$. But if two products $h_b h'_b$ and $h_c h'_c$ differ, at least $a$ pairs of opposite signs occur in the sum in (6), by adjoining $b$ or $c$ to any $j-1$ remaining slots. Its absolute value is at most $M-2a$. These bounds contradict
$$
                   2j M\tau+2\sqrt M\,\tau+\tau^2<2a.
$$
Each schedule covers at most two good histories. The bad fraction is therefore at least $1-2R/2^N$, proving (8). If one counts only schedules on physically reachable branches, complete the zero-probability branches using a continuation already present at the same parent. This need not increase the number of schedules.

## 5. A cost in physical dimension

For a **fixed prefix schedule** there is a second obstruction. In the real direct sum, put $x_S=R_Sg$ for products using the slots in $S$. By (5) at the full length and inversion of the sign expansion, $x_S\perp V_{|S|-1}$ whenever $|S|\ge j$. The inversion just multiplies by $\prod_{a\in S}h_a$ and averages over all signs. For distinct subsets $S,T$ of the same size $r\ge j-1$, take the largest differing index $b$, say in $T$. Cancel the common higher-index factors in the inner product and transfer $R_b$ to the other side. Restoring the common factors gives
$$
                   \langle x_S,x_T\rangle
                       =\langle x_{S\cup\{b\}},x_{T\setminus\{b\}}\rangle=0.
$$
The right side vanishes since $r+1\ge j$. Altogether the words on subsets of sizes $j-1,\ldots,N$ are orthonormal. For sizes through $\lfloor m/2\rfloor$ their real Gram matrix is the same on each device by moment matching. On **complex** devices with **complex** moment matching the conclusion is stronger. Use the complex span $V_s$ in (2). All transfer identities hold as complex vector equations, so these words are complex orthonormal in each device up to that cutoff. Thus each cyclic dimension is at least
$$
                          \sum_{r=j-1}^{\lfloor m/2\rfloor}\binom Nr.          \tag{9}
$$
This is exponential for $m=N+O(\sqrt N)$ with $m>N$. It applies to the fixed-prefix optimum. It does not charge the observer for the number of separate trials or equate an outcome memory with the Hilbert space of the device.

## 6. Two possible final settings suffice with earlier feedback

This section shows that the count in (1) does **not** force the last instrument to have exponentially many settings. They can be spread over the last two questions. It also shows why it matters which observer has access to the history.

Use the subset construction and level function $d(i)=\min(i,m+1-i)$ of [HORIZON](HORIZON.md#3-attainment-by-binary-projections), first on $N-1$ slots. Keep the first $N-1$ questions fixed. Normalize the earlier answers by multiplying all of them by $h_1$, so that their representative $u$ has first sign $+1$. The normalized vectors at each size $i$ for these $N-1$ signs are $a_i(u)$, with $a_0=g$. Let $G_i$ denote their Gram matrix over representatives. We set coefficients multiplying a missing $a_N$ or $G_N$ to zero.

Use additional mutually orthogonal spaces of degrees $i=1,\ldots,N$, orthogonal also to all old vectors. In each choose unit vectors $b_i(u)$ with Gram matrix
$$
  K_i=
 \begin{cases}
 I,&i<j,\\
 \dfrac{N-m+i}{i}G_{m-i}+\dfrac{j}{i}I,&i\ge j .
 \end{cases}                                                        \tag{10}
$$
These are convex combinations. In particular $K_1=I$. For each representative, setting $N$ exchanges $a_{i-1}(u)$ with $b_i(u)$ for every $i$, with identity on the remaining space. These exchanges are between consecutive degrees and $g$ is sent to distinct orthogonal tags. For representative last-prefix sign $\sigma=h_1 h_N$, the next normalized vectors, up to the overall factors $h_1^i$, are
$$
             c_i^\sigma(u)=\sqrt{(N-i)/N}\,a_i(u)
                              +\sigma\sqrt{i/N}\, b_i(u).
$$
This follows from the signed child recurrence. For $j\le i\le N$ their Gram matrix is
$$
 \frac{N-i}{N}G_i+\frac{N-(m-i)}{N}G_{m-i}+\frac{j}{N}I .
$$
This expression is invariant under $i\leftrightarrow m-i$. Therefore for each of just **two** choices of $\sigma$ there is an orthogonal exchange of the two families $c_i^\sigma(u)\leftrightarrow c_{m-i}^\sigma(u)$ **simultaneously for every $u$**. Equal Gram matrices identify the two spans by an isometry. The spaces of distinct degrees are orthogonal. Use the exchange and its inverse on the two spans.

As before, in the second model conjugate the first $N$ questions by the diagonal signs $\epsilon_i$, leave the final exchanges unchanged and negate the middle span of the final reflection if the middle exists. For both final settings swap $g$ with a separate fresh level-one tag in each device, and extend all unassigned orthogonal directions by identity. All reflections move at most one level, and differences have level sum at least $m$. The common orbit construction in [section 4 of HORIZON](HORIZON.md#4-realizing-all-the-settings-on-one-positive-energy-orbit) applies. To ensure cyclicity, each required level up to $N-1$ contains a reachable subset of that size. If level $N$ is needed, choose a $b_N(u_0)$ as a basis vector. It is reached from the full $(N-1)$-subset by the corresponding penultimate setting. The original tags and these basis choices are compatible.

The last sign decision includes $h_1^m$. The same paired contribution as before gives $B$. There are exactly $2^{N-2}$ penultimate choices and two final ones. No single final setting could suffice even with arbitrary past feedback. Two histories differing only in $h_N$ have already used the same first $N$ settings and cannot share the last one by (1). This also shows that, given the earlier schedule, the last control bit $h_1 h_N$ carries a necessary distinction.

For a timing interpretation, the labels in the clock realization can be read in strictly increasing laboratory order on a periodic device. Give each slot its own subsequent period and select the required date within that period. This assumes that waiting and external classical control are supplied. It says nothing about the cost of an autonomous closed-system implementation.

## 7. Verification and closest controls

[Products.cost](ModularTime/ProductHorizon.lean) and [Moments.schedule_count](ModularTime/ScheduleCount.lean) prove the lower bound in (1) in Lean, including the strict obstruction below the threshold. The proof uses the row deficit in [HORIZON](HORIZON.md) to get each extremal row. Equality in every prefix budget forces the vector equations [at each individual history](ModularTime/PolicyExact.lean). [Backwards induction](ModularTime/PolicyTrail.lean) handles adaptive settings. [The sign polynomial](ModularTime/PathKernel.lean) and [its equality case](ModularTime/SignsRigid.lean) enforce the reversal rule. [PrefixAgreement](ModularTime/PrefixAgreement.lean) proves that the two prefix laws coincide. These statements are independent of the numerical tests.

[Reproduction](verification/schedules.py) checks 20 exact-optimum policy designs numerically and also runs merged and randomized controls, including the error decomposition (3). Six tests realize the two-final-setting construction on continuous clocks. The code checks the character sum bound through $N=42$. The quantitative inequality (8), dimension estimate, constructions, entropy consequences and counting-law argument are mathematical proofs here. The Lean proof does not use numerical evidence or assert any of those additional claims.

The relevant costs differ across the literature. [Ohst and collaborators](https://quantum-journal.org/papers/q-2026-01-28-1988/) restrict the auxiliary quantum dimension in single-use channel identification. [Goldar and collaborators](https://arxiv.org/abs/2604.26043) study adaptive sample complexity on structured state families with local Pauli settings. [Churilov](https://arxiv.org/abs/2608.05748) treats a clock cycle carrying prescribed unitary steps, including the spectral effects of a nontrivial product around the cycle. None of these resource counts can simply be inserted into (1). Our count concerns decision-dependent **classical setting sequences** required by exact equality in a constrained transcript comparison. See [the other comparisons](HORIZON.md#7-prior-results-and-limits-of-the-comparison) and [Consensus searches C520–C528](CONSENSUS.md#c520).

