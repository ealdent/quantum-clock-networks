# How many readings certify all future records?

Suppose every pair looks like a fair, two-state clock with transition cosine
$$
               C(t)=\sum_{i=1}^k p_i\cos(\omega_i t).
$$
The weights are positive and sum to one. The frequencies are distinct and positive. How long do we have to check that those transitions keep working before we can be sure? The answer below is exact for the model of [HIDDEN-SIGNS](HIDDEN-SIGNS.md), including a **simple occupied energy**. We do not know a bound on the number of other levels, the energies or the rank of the measurement. A ground assumption is optional.

## 1. Sharp depth and one finite design

Let the candidate response law for any ordered labels $s_1,\ldots,s_n$ and answers $\sigma_j\in\{-1,1\}$ be
$$
                 2^{-n}\prod_{j=1}^{n-1}
                          (1+\sigma_j\sigma_{j+1} C(s_{j+1}-s_j)).                \tag{1}
$$
Each run starts on the same pure stationary ray $g$. All interventions are binary projective questions on the same translated orbit with the Lüders update. The settings label questions that can be asked in any order, including a return to a previous setting. They do not prescribe the chronology of the laboratory. The generator $H$ of $U_t=e^{-itH}$ is measured relative to the prepared energy, $U_tg=g$ and $\ker H=\mathbb Cg$.

**Theorem.** The smallest maximum record length which certifies (1) for all future settings, lengths and choice policies is
$$
                             L=\max(3,k+1).
$$
For sufficiency, it is enough to check the joint laws on just **$2k+1$ different settings**. Take $a>0$ with $a\max_i\omega_i\le\pi/3$. Use
$$
 \boxed{\quad 0,a,\ldots,(2k-1)a,\qquad
                 (k-\tfrac12+\tfrac{\sqrt2}{4})a .\quad}                         \tag{2}
$$
All the parameters in (1) refer to the candidate being checked. The unknown system need not initially be assumed to have these frequencies. Depth is optimal even if one has the full continuum of settings for the shorter experiments. We make no optimality claim for the number of settings, or for the number of sequences to be checked.

On passing the test, the entire reachable system is a $2^k$-dimensional exterior space as in [HIDDEN-SIGNS](HIDDEN-SIGNS.md#3-atomic-obstruction). Only the allowed atomic signs remain free. If the preparation is promised to be a ground state, the signs are fixed and the reachable system is determined up to unitary equivalence for the given dates. A failed test rejects this candidate. A passed test certifies the law only **within the model**. In particular, memory in the measuring device can invalidate the inference.

For $k=1$ with a ground promise the depth can be reduced to **two**. For $k\ge2$ the lower bound $k+1$ holds even for genuine ground preparations. All of these claims refer to exact probabilities. There is no uniform finite-precision version for unbounded energy. See [the settings argument and its limitation](MARKOV-SETTINGS.md).

### A short example

For equal weights at $1,3$ take levels $0,1,3,4$. The first reflection is the weighted sum, with coefficients $1/\sqrt2$, of the two signed bit flips on two qubits, with a $Z$ on the preceding qubit in the second flip. This is the usual exterior representation. Change the last level from $4$ to $6$, leaving the reflection unchanged. Every pair table and both one-question responses stay fixed. For settings $0,\pi/2,0$ the three-yes probability rises from $1/8$ to $1/4$. The discrepancy for general $k$ has an explicit determinant formula in section 4.

The more general [rank theorem](RECORD-RANK.md) has a Lean proof for arbitrary families of questions. It gives the sharp depth $2k+1$ when the occupied level may be degenerate. [LAST-LEVEL](LAST-LEVEL.md) studies the opposite outcome of the test. It explains why a deviation at the last possible depth can disclose signs that a perfect pass would leave hidden.

## 2. The information in a repeated setting

We first prove the result with all settings available. Write $R_s=2P_s-I$ and $W_j$ for the complex span of all states after at most $j$ answers, retaining their original norms. Equivalently one can use products of at most $j$ reflections applied to $g$. The real Gram matrix of $R_tg$ is $C(t-s)$ by the two-question mismatch formula. In particular the spectral distribution of $Rg$ is supported on the signed frequencies with the prescribed absolute masses.

For outcome projections $E,F$ at $s,t$ and the predicted transition $b$, every prefix $v$ obeys
$$
 \|EFEv-bEv\|^2
   =\Pr(v,E,F,E)-2b\Pr(v,E,F)+b^2\Pr(v,E).                                    \tag{3}
$$
Here $v$ abbreviates the specified prefix, including its answers. The right side is zero for (1). The two outcomes of $E$ at $s$ give both diagonal blocks of the reflection at $t$. Consequently with $q=L-3$ we have
$$
        \{R_s,R_t\}v=2C(t-s)v\qquad(v\in W_q),                                    \tag{4}
$$
where $\{A,B\}=AB+BA$. This step is also valid for a finite collection of settings when the spaces $W_j$ use just those settings. A zero probability causes no division by zero.

To use (4), choose real linear combinations of the reflections corresponding to the cosine and sine axes of the first-vector orbit. The latter is the real span of the $2k$ harmonics. A real combination of zero first-vector norm squares to zero on $W_q$ by (4), hence annihilates it by self-adjointness. Thus the axes act unambiguously there. Combining the two axes of each plane as in [HIDDEN-SIGNS](HIDDEN-SIGNS.md#3-atomic-obstruction) gives operators $D_i$ with the creation and annihilation relations
$$
  \{D_i,D_j\}=0,\qquad \{D_i^*,D_j^*\}=0,\qquad
  \{D_i^*,D_j\}=\delta_{ij} I
                             \quad\text{on } W_q .                              \tag{5}
$$
Translations act by a phase on each such operator restricted to $W_q$. This follows by acting on the linear combinations and using invariance of $W_q$ under the group. There is no assertion about arbitrary products of the operators yet.

If $k\ge3$ then $q\ge1$. The one-vector argument in [STATIC-SPLITS, section 4](STATIC-SPLITS.md#4-what-can-the-reader-find-out-in-three-questions) implies that each atom has a single sign. For $k=1,2$, (4) on $g$ already forbids a split by [the resonance criterion](STATIC-SPLITS.md#1-the-criterion). That criterion needs only (4) on $g$, the real Gram and fairness. With a ground promise the conclusion follows immediately from the first-vector spectrum.

Choose $D_i$ to raise by the resulting signed energy $e_i$ so that $D_i^*g=0$. Put $K=\mathbb C^k$ with orthonormal coordinates $u_i$ and
$$
                  f_t=\sum_i \sqrt{p_i}\,e^{-ie_i t}u_i .
$$
The orbit spans $K$ over $\mathbb C$ because the frequencies are distinct. On $W_q$ the reflection is the sum of $\sum_i (f_t)_iD_i$ and its adjoint. For $k=1$, $R_tg$ is a phase times one fixed unit vector and $R_t^2g=g$ fixes its return. This proves the one-mode upper bounds.

### The part of the exterior algebra we can already justify

Take $k\ge2$ and $q=k-2$. Identify $g$ with the vacuum. For products of up to $q+1=k-1$ creation operators applied to $g$, the vectors for strictly increasing lists are orthonormal and all products reduce by alternation. To check this, move one annihilator from the bra across the creation operators in the ket by (5). At every interchange at most $q$ creators stand to the right. The terminal annihilator kills the vacuum. The resulting signed deletion recursion gives the ordinary exterior inner product, including zero between different lengths. This proves the identification
$$
                W_{k-1}=\bigoplus_{j=0}^{k-1}\bigwedge^j K ,
$$
since one may also expand all products of at most $k-1$ reflections using the same relations. The group acts by the sum of the signed energies of the occupied modes on each basis vector. On layers through $k-2$, $R_t$ acts by exterior creation $f_t\wedge\cdot$ plus its adjoint. This argument uses neither a global irreducibility assumption nor a finite-dimensional bound on a competitor.

## 3. The last missing vector

Write $\ell_t(v)$ for the coefficient of $u_1\wedge\cdots\wedge u_k$ in $f_t\wedge v$ for $v\in\bigwedge^{k-1}K$. It is a unit functional. The projection of $R_tv$ onto the layers through $k-2$ is exactly the annihilation part by self-adjointness. The remaining part has norm $|\ell_t(v)|$ since $R_t$ is isometric. Consequently it is $\ell_t(v)h_t$ for some fixed unit vector $h_t$ for each $t$, perpendicular to $W_{k-2}$.

Apply (4) to $z\in\bigwedge^{k-2}K$ and project off $W_{k-2}$. The result is
$$
                    (h_t-h_s)\,\ell_t(f_s\wedge z)=0.                           \tag{6}
$$
When $f_t,f_s$ are independent, some coefficient in (6) is nonzero. When they are dependent a third setting independent of both suffices. This is where using a **return to the first setting** in (3) matters. Merely comparing norms of the two paths would leave a spurious phase freedom, even in a system with one level left to find.

Thus $h_t=h$ for all $t$. Write $T=\sum_i e_i$. By covariance of the exterior coefficients, $h_t=e^{itT}U_t h_0$. Hence $h$ has energy $T$, different from every $T-e_i$ on the preceding layer. It is perpendicular to all of $W_{k-1}$. Simplicity excludes $T=0$, as well as any earlier nonempty zero subset sum. Now $R_t$ sends the unit vector dual to $\ell_t$ to $h$, so $R_t h$ is that same dual vector by involutivity. This is exactly the last exterior layer. Every test preserves this $2^k$-dimensional space and it is generated from $g$. Equation (1) follows at every length by the full anticommutation relations.

The proof actually required only the first fair law, the two-reading real Gram and (4). [MARKOV-SETTINGS](MARKOV-SETTINGS.md) shows how to extend precisely these facts from (2) to the real line.


## 4. A clock that fails exactly one question later

For $k\ge2$ take all-positive signs. In the exterior construction change the energy of the very last basis vector from $T$ to $T+\delta>0$ with $\delta\ne0$. Leave $R$ at date zero unchanged. Every record through length $k$ agrees with (1). Indeed, up through $k-1$ questions the states agree. The next probability is a diagonal expectation of a projection on $W_{k-1}$ and the extra top component of the image is orthogonal to that space. Both clocks still have a simple ground. If the settings must be periodic one can take a positive shift respecting that period.

Here is the exact surplus for a whole family of length $k+1$ records. Choose $k-2$ initial settings $t_1,\ldots,t_{k-2}$ and append $s,t,s$. Specify any outcomes, requiring just that the two at $s$ agree. Put
$$
                M=(f_{t_1},\ldots,f_{t_{k-2}},f_s,f_t).
$$
Then
$$
 \boxed{\quad
   \Pr_{\rm changed}-\Pr_{\rm original}
               =4^{-k}|\det M|^2(1-\cos(\delta(t-s))).
       \quad}                                                                      \tag{7}
$$
To see this, use (3). The two shorter terms agree, and the original right hand side is zero. For $E=(I+\sigma R_s)/2$, $F=(I+\tau R_t)/2$,
$$
     EFE-bE=\tfrac{\sigma\tau}{4}E\,(\{R_s,R_t\}-2C(t-s)I).
$$
On the prefix state the factor in parentheses acts only on the top prefix layer of degree $k-2$. That component is the wedge of the first $k-2$ vectors in reverse order times a sign and $2^{-(k-2)}$. The image of the factor is a multiple of the last basis vector, with modulus $2^{-(k-2)}|\det M|\,|e^{-i\delta s}-e^{-i\delta t}|$ by the calculation in (6). The last projection $E$ gives half the squared norm on this vector. This proves (7). Consecutive small equally spaced settings for the columns give a nonsingular Vandermonde matrix and a nontrivial phase. Reversing just the final outcome changes the sign of the difference because the preceding record agrees.

For $k=1$ without a ground promise, use energies $0,\omega,-\omega,2\omega$. Let $R$ interchange $g$ with the equal sum of the two middle eigenvectors, normalized. Interchange their normalized difference with the last vector. Odd words have zero expectation by parity. The two-answer law follows from this and the cosine Gram. The split contradicts the three-answer conclusion. With a ground promise a single reading cannot distinguish two different positive frequencies, completing the sharpness statements.

### Why a short certificate can still require high precision

Every column of $M$ has norm one. The discrepancy in (7) is at most $2/4^k$ for a *specified* record. There are $2^k$ records with agreeing answers at the two $s$ settings and the same number with disagreeing answers. The **total variation** on that whole schedule is exactly
$$
                       2^{-k}|\det M|^2(1-\cos(\delta(t-s))).
$$
These bounds are attained for uniform weights and orthogonal columns, for example equally spaced positive frequencies $1,\ldots,k$ with settings spaced $2\pi/k$ and $\delta=k/2$. There is no conflict with the much smaller parameter count in the transition formula. The discrepancy has to reach the final level and affect an observable probability.

## 5. Previous work and scope of the claim

[Temporal dimension tests](https://arxiv.org/abs/2102.04608), [certification of temporal correlations](https://arxiv.org/abs/2206.06092) and [multi-qubit certification using temporal inequalities](https://arxiv.org/abs/2404.02709) already show how much structure can be inferred from repeated measurements. [Certification using any full-rank preparation](https://arxiv.org/abs/2309.05735) treats a different preparation condition. Equivalence of finite quantum machines can also be tested by finite words, with dimension-dependent length bounds, as in [Wang, Li and Ying](https://arxiv.org/abs/1811.07722) and [Wang, Liu and Ying](https://arxiv.org/abs/1901.02173). The two-state probability rule here concerns this specific family of allowed measurements. Conclusions about arbitrary interventions on an open process would require a different operational definition, as in [Taranto et al.](https://arxiv.org/abs/1805.11341).

The candidate results are the **exact depth for this law**, its finite set of calibrated settings in an unbounded-dimensional model, and the last-level formula (7). [Direct computations](verification/markov_depth.py) independently check the two-mode gap with exact coefficients and the general surplus and total variation on examples through six modes. The ingredients include state-dependent projection identities, the standard exterior representation and ordinary Fourier interpolation. Their use does not establish historical priority. The certification is about settings we can interrogate. It presupposes the right to select a sequence of interventions and a stationary translation model. It does not imply that such interventions arise autonomously.


## 6. Formal upper bounds

[`ModularTime.Clifford.Cosine.sharp`](ModularTime/CliffSharp.lean) takes a complex inner-product space of arbitrary dimension, a unit vector, a family of self-adjoint involutions, and isometric translations intertwining the labels with that simple fixed vector. It takes **all measured joint probabilities through $\max(3,k+1)$** for the real cosine prediction and concludes the probability for every list. It does not assume a decomposition of the physical operator, a restriction on the rank, or single signs. In the code $a_i^2=p_i$ and the most recent question is at the head of the list. [`Cosine.unrestricted`](ModularTime/CliffDouble.lean) gives the bound at depth $2k+1$ with no translation assumptions on the device. [RECORD-RANK](RECORD-RANK.md) gives the algebraic proof and source links for the common core.

The proof through depth four is implemented in [CliffLift](ModularTime/CliffLift.lean), [CliffFlow](ModularTime/CliffFlow.lean), [CliffSign](ModularTime/CliffSign.lean) and [CliffPlanes](ModularTime/CliffPlanes.lean). The real Gram directions act by the same real linear combinations of the actual reflections. A coefficient choice need only be unique on the required prefix space. For two orthogonal unit axes with operators $A,B$ in one rotating plane, the area element $ABg$ is invariant. Hence $ABg=zg$ for a scalar. The relations on $g$ and one additional layer give $z^2=-1$ and $Bg=zAg$. Each plane contributes just one complex direction. [CliffTones](ModularTime/CliffTones.lean), [CliffIsolate](ModularTime/CliffIsolate.lean) and [CliffClock](ModularTime/CliffClock.lean) specialize the argument to signed cosine measurements. They derive the span of the harmonic axes by eliminating one unwanted frequency at a time with a sum of opposite translates.

The small cases have a second proof independent of the general resonance test. Three readings already make $ABg$ invariant, by moving any zero Gram combination through one reflection. For two distinct planes, vectors from the different planes are complex orthogonal by isometry of translations and the unequal cosine factors for their sums of opposite shifts. Acting on $Ag$ with the reflection at $t$ and at $-t$ and adding the norm squares leaves a constant plus two terms proportional to $\sin^2(\omega_i t)$ and $\sin^2(\omega_j t)$. Distinct positive frequencies force both coefficients to vanish, as seen by comparing $t$ and $2t$. The coefficient on the first plane forces $|z|=1$. This makes $Bg=zAg$ by equality of norms. For one plane the tested reflection at zero is already a multiple of the cosine axis. See [CliffSpin](ModularTime/CliffSpin.lean), [CliffDistinct](ModularTime/CliffDistinct.lean), [CliffRates](ModularTime/CliffRates.lean), [CliffPair](ModularTime/CliffPair.lean) and [CliffSmall](ModularTime/CliffSmall.lean).

These formal conclusions are about **sufficiency of the depth when every setting is available**. The finite design, converse examples, and physical uniqueness statements have their own arguments above. The theorem name `sharp` refers to the cutoff whose optimality is proved separately.

