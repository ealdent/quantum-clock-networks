# Can an observer see dephasing of their own material records?

**Yes, conditional on coherent joint access to matter and memory.** One existing bit can reveal the difference. With many simultaneous, noisy correlations, an observer who can read their whole memory can get arbitrarily close to perfect discrimination while the probability of a wrong *entire string* on **every sharp classical calibration** tends to zero. Requiring exactly zero error at any finite size kills the signal. The distinction between sharp calibrations and coherent superpositions is crucial.

These comparisons test two specified material states in the **same** gravitational gain sector. They do not detect mere loss of coherence between different values of the geometric reading. They do not identify the physical cause of material dephasing.

## 1. Embedding and allowed tests

Adopt the [geometric reduction](../../jt-clock-review/README.md). For the signed convention $G=K+i\hbar\partial_s$, a physical section is represented by
$$
V_g(s)\psi=e^{i(K-g)s/\hbar}\psi,\qquad s=\log(u_*/L).
$$
A fixed-gain section is understood in its physical fiber. It is not normalized by integrating a constant density over the real line. We use a finite representation of material charges in that fiber. This assumes access to the specified multiplicities, without deriving them from the full Jackiw–Teitelboim field algebra.

An observer has $n$ binary memory slots $M$ paired with $n$ binary material modes $S$. Restrict each pair to one excitation. Its two alternatives are
$$
|0\rangle=|0\rangle_M|1\rangle_S,\qquad
|1\rangle=|1\rangle_M|0\rangle_S .
$$
This is the whole allowed pair space. No ancillary levels participate. Let $N$ be the number of occupied memory slots. On the allowed space take $K=K_0+\Delta N$, with $K_0$ scalar. This arises if the gap difference of the two members is the same in each pair. It also works as a multiplicity space with a common spectator boost operator, inaccessible to the comparator. The equal-gap case has $\Delta=0$. We impose $[R,N]=0$ even then to exclude an external phase standard. Individual record projectors commute with $G$, so removing cross terms between memory words preserves the exact constraint. Both alternatives are admitted at every $g$.

Let $x$ run over binary words, $|x|$ denote weight, and $D=2^n$. In either model the observer reads the memory words through one fixed joint comparator $R$,
$$
E_y=R^\dagger |y\rangle\langle y|R,\qquad [R,N]=0 .
$$
These are the restrictions of memory-only projectors to the code, conjugated by a unitary on the code. The comparator needs access to **both** the sampled material and memory. It has no output register beyond these bits. One can use a fixed classical predicate on the observed word, or just the designated first bit. All tests commute with $G$ and have identical predictions in the affine and fractional descriptions. A fixed underlying complex phase convention across slots is an input. No absolute phase or clock calibration is used.

Equivalently compare the two states $R\rho R^\dagger$ and $R\mathcal D(\rho)R^\dagger$ on the ordinary memory display, where $\mathcal D$ projects onto the complete word with every outcome counted. The notation expresses a comparison of two static hypotheses. It prescribes neither a sequence nor a time at which $R$ is switched on. In this representation the tested dephasing is in the transformed record projectors $R|x\rangle\langle x|R^\dagger$. Dephasing in the **display itself** is invisible to a display readout. An observer limited to the original memory alone always sees the same marginal. The distinction here requires access to a different, generally incompatible physical relation.

The states below have **both** complete local marginals $I/D$ on $M$ and on $S$. The reason is that each word is paired with its distinct complementary matter word, and each has weight $1/D$. Dephasing gives $I/D$ on the code, also with those same local marginals. This is a perfectly informative classical record about the complementary word. No symbol means ready. The code constraint, specific correlations and ability to compare coherently are real resources. A comparator restricted to the code cannot exploit a clean independent degree of freedom outside it.

## 2. Exact finite answer using one designated memory bit

Consider the coherent model
$$
|w_\phi\rangle=D^{-1/2}\sum_x e^{i\phi|x|}|x\rangle,\qquad
\rho=(1-v)I/D+v|w_\phi\rangle\langle w_\phi|,\quad 0\le v\le1 .
$$
It has full code rank for $v<1$. The comparison state is $\mathcal D(\rho)=I/D$. Neither the unknown shared phase $\phi$ nor its geometric shift $\Delta s/\hbar$ affects an admissible probability. The result also holds if the common phase is averaged uniformly. Averaging *independent* phases per slot would erase the signal completely.

Use equal prior weights. With the decision carried by just the designated bit, optimal success is
$$
\boxed{P_{\rm bit}=\frac12+v\left(\frac14-\frac{1}{2D}\right).}
$$
One pair gives chance. Two give $5/8$ at $v=1$ and $9/16$ at $v=1/2$. The latter comparison has no zero eigenvalues anywhere on the allowed space. Within weight one of the two-pair example the comparator is simply a 45-degree rotation between the words 01 and 10.

**Proof.** The charge-$k$ subspace has $d=\binom nk$ words, of which $r=\binom{n-1}{k-1}$ have the designated bit set, taking $r=0$ at $k=0$. Let $P$ select that bit. The acceptance projector $Q=R^\dagger P R$ has rank $r$ in each block. The collapsed state's yes probability is $1/2$. The pure component has block weights $d/D$ and is the uniform vector $w$ within each block up to phase. Accepting it certainly is possible exactly where $r>0$. The empty block has probability $1/D$. Interchanging yes and no yields the same optimum by complementing all labels. This proves the claim.

For $0<k<n$ let $e,f$ be normalized sums of bit-one and bit-zero words. Write $w=u e+b f$ where $u=\sqrt{k/n}$ and $b=\sqrt{1-k/n}$. Rotating just their plane by the matrix with rows $(u,b)$ and $(-b,u)$ maps $w$ to $e$. Other directions are unchanged. This construction attains the bound using only real elements within fixed charges.

## 3. Sharp calibration tradeoff

A sharp calibration asks how faithfully a unitary comparator returns a definite original label on the basis state $|x\rangle$. There is no claim of a hidden definite label on a coherent trial. For the designated bit the sum of error probabilities in one block is $2t$, where
$$
t=\operatorname{tr}((I-P)Q)=\operatorname{tr}(P(I-Q)).
$$
This equality follows from equal ranks. For a required yes probability one on $w$, $Q$ must contain $w$, so $t\ge b^2$. A single plane rotation above suffices. For nonzero visibility the **least mean designated-bit error at the optimum** is therefore
$$
\boxed{\epsilon_{\rm bit}=D^{-1}\sum_{k=1}^{n-1}2(1-k/n)=(n-1)/D .}
$$
The same rotation's *whole-string* error summed in that block is
$$
4(1-u)-(1-u)^2(1/r+1/(d-r))\le4,
$$
by squaring its diagonal entries. Thus mean whole-string error is at most $4(n-1)/D$. Some rare calibrations can have high error in this construction.

**Full curve.** For a budget $t\le b^2$ the greatest pure-component yes probability within a nontrivial block is
$$
A_k(t)=(u\sqrt{1-t}+b\sqrt t)^2 .
$$
Indeed $\|(I-Q)e\|^2\le t$ and $\|(I-Q)f\|^2\ge1-t$ by the trace bounds. Hence $\|(I-Q)w\|\ge b\sqrt{1-t}-u\sqrt t\ge0$. The plane rotation with sine $\sqrt t$ attains equality. Beyond $b^2$ the optimum stays one. For a total mean error budget $a$ maximize $\sum d A_k(t_k)$ over nontrivial blocks under $\sum 2t_k\le Da$, then add one for the all-ones word and divide by $D$ to get pure yes probability. Mix with the visibility and compare against $1/2$ as above. Each curve is concave. An explicit optimum below saturation chooses
$$
t_k=\tfrac12\left(1+\frac{b^2-u^2-\lambda/d}
{\sqrt{(b^2-u^2-\lambda/d)^2+4u^2b^2}}\right)
$$
with $\lambda\ge0$ chosen to exhaust the budget. This follows by differentiating $dA_k(t)-\lambda t$ and summing the separate optimality inequalities. Take the limit for zero budget. At $n=1$ there are no such blocks.

High full-string accuracy on classical calibrations does not conflict with the [earlier binary bound](../../black-hole-time/collapse/README.md). The two hypotheses here differ by dephasing **all words**. The coherent superpositions inside either designated-bit group also change. Dephasing just the binary decision or preserving all coherent superpositions of a group would be different requirements.

## 4. Nearly certain detection with vanishing worst-case string error

Here the observer can read the whole string and classify it by membership in a fixed set. No further bit stores that classification. This relaxes the single-bit output condition. Strengthen the noise model by taking $n=2m$ simultaneous pairs, each with the same mixed state on its code
$$
\rho_{\eta,\phi}=\tfrac12\begin{pmatrix}1&\eta e^{-i\phi}\\
\eta e^{i\phi}&1\end{pmatrix},\qquad 0<\eta<1.
$$
Compare $\rho_{\eta,\phi}^{\otimes 2m}$ and its word-dephasing $I/2^{2m}$. Both have full support in the allowed space, even at fixed contrast as $m$ grows. The same result holds for a mixture over the common $\phi$. The independence assumption refers to spatial degrees of freedom conditional on the common phase. There are no repeated trials in time.

**Theorem.** Put $\delta=\exp(-m\eta^4/32)$. There exists a single real, charge-conserving comparator and a predicate of its displayed string with
$$
\begin{aligned}
\Pr(\text{miss}\mid\text{coherence})&\le\delta,\\
\Pr(\text{false positive}\mid\text{dephasing})&\le2\sqrt{\delta},\\
\max_x\Pr(\text{any wrong letter}\mid\text{sharp calibration }x)
&\le 2(\delta+\sqrt{\delta}) .
\end{aligned}
$$
All three tend to zero. The estimates are conservative and can be vacuous at small size. Perfect discrimination at any finite size is excluded by full support. Exactly zero calibration error forces a diagonal unitary in the word basis, making all display probabilities identical.

**Step A. A projector rare on every classical string.** Group the pairs in disjoint twos. Within each group take
$$
X_j=|01\rangle\langle10|+|10\rangle\langle01| .
$$
The $X_j$ commute with one another and $N$ and have spectrum $-1,0,1$. On the coherent product each has mean $\mu=\eta^2/2$ independently of phase. On every sharp calibration each has mean zero. Spectral outcomes are independent under either product specification. Define $P$ to be the spectral projector of $\sum X_j$ onto values at least $m\mu/2$. This is a definition of a subspace, without reading or storing any intermediate outcomes.

For any one of these bounded variables the second derivative of the log moment generating function is the variance under exponential tilting, at most one. Integrating twice gives $\mathbb E e^{t(X-\mathbb EX)}\le e^{t^2/2}$. Multiply over the groups and apply the exponential Markov inequality with $|t|=\mu/2$. The coherent weight outside $P$ is at most $\delta$ and $P_{xx}\le\delta$ for **every** word. This calculation does not yet place the result inside the observer.

**Step B. Fit the subspace into a classical display.** Work in each charge block of size $d$. Let $r$ now denote the rank of $P$ there. Since $r\le d\delta$, skip the block and flag nothing if $r=0$. Otherwise select any $t=\lceil\sqrt{rd}\rceil$ display words as the flagged set with projector $T$. Then
$$
t/d\le2\sqrt\delta,\qquad r/t\le\sqrt\delta.
$$
There exists a real rank-$r$ projector $Q\le T$ having every diagonal entry on the flagged set equal to $r/t$. For example take pairs of real sine and cosine modes on these $t$ coordinate labels, each pair contributing $2/t$ to every diagonal. Use the constant mode if an odd number is needed. For the full rank case take $T$. The auxiliary numbering of display labels carries no temporal interpretation.

**Step C. Rotate without a ready register.** There is a real orthogonal $R$ with $RPR^\dagger=Q$ and
$$
I-\tfrac12(R+R^\dagger)\ \le\ P+Q .
$$
To see this, choose orthonormal bases of the two ranges with overlap matrix diagonal and nonnegative by singular value decomposition. Equal directions remain fixed. The other matched vectors span mutually orthogonal planes and have inner product $c\in[0,1)$. Rotate each first vector to its partner through the smaller angle. On the plane the left side is $(1-c)I$ and $P+Q$ has eigenvalues $1\pm c$. Act as identity on the remaining complement. This proves the operator inequality.

The accepted word effect $R^\dagger T R$ contains $P$ and has trace $t$ in this block. The first two bounds follow by summing blocks. On every basis word,
$$
1-|R_{xx}|^2\le2(1-\operatorname{Re}R_{xx})
\le2(P_{xx}+Q_{xx})\le2(\delta+\sqrt\delta)
$$
as claimed. Existence of a collective operation is assumed. The result supplies no low-complexity, local or autonomous implementation inside a particular gravitational field theory.

**One control that changes the conclusion.** A coherent superposition can rotate almost entirely into flagged words even though each individual word barely moves. Hence the theorem does not preserve an arbitrary quantum state, an external reference entangled with the memory, or the observer's original interference pattern. A hidden perfect copy of each word would remove all visible coherence before this test. If one insists on a uniform small change for *all* states rather than just sharp strings, the difference of any displayed event between the two models is at most twice that uniform trace-distance change by the triangle inequality. Likewise the observer has no power if the internally available algebra is restricted to observables diagonal in the original memory.

## 5. What is and is not decided

A common unknown phase, complete loss of phase between different total charges, or dephasing of the **geometric reading** does not erase the within-charge interference tested here. By contrast a projection resolving every material word does. The observer tests coherence between rival *material records* under a specified comparison. If inaccessible systems already store those labels, or there is independent phase randomness, the corresponding reduced data are consistent with a theory without physical collapse. No single interpretation follows.

The proposed states require pre-existing organized correlations. Neither a blank memory, a fresh probe for each tick, a single selected outcome, nor any interval of evolution is part of the argument. The observer is an internal readable degree of freedom with an allowed joint comparator, not an account of consciousness, apparatus formation, or control without a clock. The same algebraic discrimination works at $\Delta=0$, when geometric flow is trivial on this code. Thus success here is especially poor evidence that collapse creates time.

[Internal.lean](Internal.lean) checks the charge obstruction, the scalar plane bounds and saturation, calibration sums, binomial success bound, the principal-plane inequality and the rounding bounds. [check.py](check.py) verifies the finite comparator with exact quadratic arithmetic and combinatorial cases. The embedding, concentration argument, construction of accessible subspaces and physical interpretation remain written arguments. The many-slot result is a mathematical proposal without a priority claim.
