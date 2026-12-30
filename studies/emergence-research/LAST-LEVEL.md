# A deviation can reveal the signs that exact agreement hides

Consider a clock that passes every ordinary test in [MARKOV-DEPTH](MARKOV-DEPTH.md) up to length $k$ for $k$ distinct positive frequencies, but **fails** at length $k+1$. We know the exact joint probabilities for any ordered settings through that length. What can be learned from this first failure?

For $k\ge4$ there is an inverse theorem without assuming a ground, nonresonant levels, finite Hilbert dimension or a rank bound. It also applies at $k=2,3$ if every first-vector frequency has only one sign in the class being compared. That promise follows, for example, from a ground condition. At $k=3$ it follows from the absence of the resonance in [STATIC-SPLITS](STATIC-SPLITS.md). We retain stationarity, a simple occupied energy, a pure preparation and the binary projective update from [HIDDEN-SIGNS](HIDDEN-SIGNS.md).

**Main result.** Up to simultaneous complex conjugation, the records recover

* every signed energy of $Rg$ and its weight,
* the **full complex overlap** of one additional vector under translations, hence its spectral distribution including the signs,
* one scalar function of a remaining self-adjoint contraction, with a necessary and sufficient test for a proposed completion.

With the signs oriented, these data decide whether a ground explanation exists and whether all reachable levels are forced to be on that side. In particular, if just one energy of the top exterior state was moved, the data recover **which signed clock and which new energy**, with no prior assurance that the change involved just one level. In that case the entire reachable model is recovered.

This is discontinuous as a question of identifiability. If the deviation disappears exactly, all admissible sign choices return and are indistinguishable for *all* lengths. Tiny discrepancies can suffice mathematically. They need not suffice at a given experimental precision.

## 1. Everything except the last layer

Use the notation of [MARKOV-DEPTH, section 2](MARKOV-DEPTH.md#2-the-information-in-a-repeated-setting). Write $e_i=\pm\omega_i$ for the actual signs, $K=\mathbb C^k$, $f_t=(\sqrt{p_i}\exp(-ie_it))_i$, $T=\sum_i e_i$. For $k\ge4$, the four-answer argument supplies pure signs. When $k=2,3$ we use the stated hypothesis. We first prove a structural assertion under the law through length $k$, whether or not the next answer fails.

**Assertion.** The states through depth $k-1$ span exactly
$$
                     V=\bigoplus_{j=0}^{k-1}\bigwedge^j K .
$$
Their dynamics are the exterior dynamics. The action of $R_t$ on $V$ has the usual creation and annihilation form except that creation into the very last layer now uses **one moving unit vector**
$$
                         h_t=e^{itT}U_t h,\qquad h\perp V.                      \tag{1}
$$
Let $\ell_t$ be the scalar coefficient of the last creation as in [MARKOV-DEPTH](MARKOV-DEPTH.md#3-the-last-missing-vector). Thus $R_t$ interchanges the vector dual to $\ell_t$ and $h_t$. On the remaining orthogonal complement there can be an arbitrary translated self-adjoint involution.

### Proof of the assertion

For $k=2$ we already know $V$ through layer one. Skip to the last paragraph of this proof. For $k\ge3$ put $r=k-2$. The shortened version of [the repeated-setting proof](MARKOV-DEPTH.md#2-the-information-in-a-repeated-setting) gives the anticommutator relation on $W_{r-1}$ and identifies $W_r$ with the first $r+1$ layers, numbered from zero. On inputs of degree $r$, subtract the known annihilation part of $R_t$ to get a map $Y_t$ perpendicular to $W_{r-1}$. Then
$$
 \|Y_tv\|=\|f_t\wedge v\|,\qquad
       Y_t(f_s\wedge z)=-Y_s(f_t\wedge z),\quad z\in\bigwedge^{r-1} K .             \tag{2}
$$
The first equality uses isometry and the known lower compression. The second uses the anticommutator one level below. The second identity makes $Y_t$ extend complex linearly in $f_t$. Indeed any linear relation in the $f_t$ yields the same relation on inputs $f_s\wedge z$ and these span. The extended multilinear map alternates also across the first slot. Thus
$$
                   Y_tv=B(f_t\wedge v),\qquad B:\bigwedge^{k-1}K\to W_{r-1}^\perp.
$$
By covariance $B$ intertwines translations. Each basis vector omitting index $i$ maps to energy $T-e_i$, distinct for different $i$. Therefore $B^*B$ is diagonal. It compresses to the identity on $f_0\wedge\bigwedge^{k-2} K$, a hyperplane whose normal has no zero coordinate. This forces $B^*B=I$. In fact for a diagonal difference use two vectors of the hyperplane with supports $\{i,j\}$ and $\{i,l\}$ for distinct $i,j,l$. Their matrix entry isolates the diagonal at $i$.

One must still show that the new layer is **orthogonal** to degree $r$. Equality of the energies of different-size subsets is allowed. Here are details to handle that possibility.

Use the signed complementary-index maps from degrees $k-1,k-2$ to degrees $1,2$ on the coordinate wedge bases. These are the complex-linear extensions of the usual real oriented complement. Let $A:K\to\bigwedge^2 K$ be the compression of $B$ to degree $k-2$ in these coordinates, and $f=f_0$, which is real with nonzero entries. Energy conservation permits $A_{ij,l}\ne0$ only if $e_i+e_j=e_l$.

The images by $R_0$ of degrees $r$ and $r-1$ are orthogonal. Subtracting the known parts says $B(f\wedge\bigwedge^r K)$ is orthogonal to $f\wedge\bigwedge^{r-1}K$. In complementary coordinates this is
$$
                  A(f^\perp)\subset f\wedge K .
$$
Indeed the complementary-index map takes forms containing $f$ to forms in $f^\perp$, as can also be checked after a real oriented change of basis. Thus $f\wedge A u_l=f_l Z$ for a common three-form $Z$ and each coordinate vector $u_l$. Each triple component of $Z$ must vanish. Otherwise all $k$ different $e_l$ must occur as sums of two of the three energies of that triple. For $k>3$ this is impossible. For $k=3$ each of the three pairs would have to sum to the remaining energy, impossible with nonzero energies. Finally, for a fixed $l$, any allowed pair $i,j$ in $A u_l$ has no competing pair in a triple containing $i,j$, since the energies are distinct. Wedging with $f$ then forces its coefficient to vanish. Hence $A=0$. This proves the required orthogonality, so $B$ adds the entire next layer and gives the claimed dynamics up to it.

It remains to justify (1). At this point the lower action is known on layers through $k-2$, also for $k=2$. On layer $k-1$ the remainder after annihilation is $\ell_t(v)h_t$ for a unit $h_t\perp W_{k-2}$ by isometry. The compression of this remainder to layer $k-1$ is self-adjoint. It is therefore a real multiple of the rank-one projection dual to $\ell_t$. Its expectation on every state after $k-1$ answers is zero since the $k$th answer agrees with the exterior model. Some such state has nonzero $\ell_t$ on its last component, by completing $f_t$ to a basis from the orbit. The real multiple is zero. Thus $h_t\perp V$. Covariance gives (1) and involutivity fixes the return. Conversely this form automatically gives (1) of [MARKOV-DEPTH](MARKOV-DEPTH.md) through length $k$. Simplicity has already ruled out any zero nonempty **proper** subset sum. The full sum $T$ could be zero at this stage.

## 2. A measurable product of two unknowns

Let $\eta(d)=\langle h_s,h_{s+d}\rangle$ with inner products linear in the second argument. This is the characteristic function, with negative exponent, of the energy of $h$ **minus $T$**. Put $b(d)=1-\operatorname{Re}\eta(d)$. Define
$$
              D(x_1,\ldots,x_k)=\det(f_{x_1},\ldots,f_{x_k}).
$$
In the experiment with prefix $x_1,\ldots,x_{k-2}$ and final $s,t,s$, fix the prefix outcomes and either middle answer at $t$. For each sign at $s$, subtract the prediction (1) in [MARKOV-DEPTH](MARKOV-DEPTH.md) for the record ending with that same sign. Sum over these two records. Then
$$
     \frac{4^k}{2}\sum_{\pm}
           \left(\Pr_{\rm observed}-\Pr_{\rm predicted}\right)
          = |D(x_1,\ldots,x_{k-2},s,t)|^2 b(t-s).                                  \tag{3}
$$
This is the same norm-square calculation as [equation (7)](MARKOV-DEPTH.md#4-a-clock-that-fails-exactly-one-question-later), with $h_s-h_t$ replacing the scalar phase difference. Summing the two outer signs uses complementary projections, so an unknown action in the additional space cancels out.

A failure at length $k+1$ implies $b$ is not identically zero. Otherwise $h_t$ is constant by equality of unit vectors and the record is Markov forever. The zero set of $b$ is the closed subgroup fixing $h$ in (1). Consequently $b$ is positive on a dense open set.

## 3. Recovering the signs for $k\ge3$

Suppose a second solution gives $D',b'$. Interchange two columns of the setting list in (3) to put any pair last. For a dense open set of $k$-tuples both determinants and all the pair factors are nonzero. This follows from real analyticity of the determinants, their nonzero Vandermonde examples, and the preceding subgroup argument. On this set $b'(u)/b(u)$ is the same for every pair difference $u$ in the tuple. For $k\ge3$ two such differences can be specified independently. By density and continuity the ratio is a single positive constant wherever defined and $b'$ is that constant times $b$ everywhere. The two squared determinants are proportional.

Their independent averages over expanding intervals are both $k!\prod_i p_i$. This follows by expanding the determinants and averaging each column phase separately. So the constant is one. This already recovers $b$ even without knowing the signs.

To recover the signs, put $K_E(z)=\sum_i e^{-ie_i z}$, with no weights. Average $|D|^2$ over just the last $k-m$ dates independently. Expansion by subsets of rows, followed by the Gram determinant identity, gives
$$
         (k-m)!\left(\prod_i p_i\right)
                     \det [K_E(x_j-x_i)]_{i,j\le m}.                          \tag{4}
$$
For $m=2$ this determines the modulus of $K_E$. For $m=3$ it gives the real part of
$$
                     K_E(x)K_E(y)\overline{K_E(x+y)} .
$$
The modulus of this last quantity is known too. Its imaginary part is real analytic. Equality of its square for two solutions implies equality up to **one global sign**, because a product of real analytic functions zero on a connected open set has one factor identically zero. Conjugate the second solution if necessary. Near zero, $K'_E/K_E$ now has unit modulus and obeys the local multiplicative equation, hence is an exponential of linear imaginary phase. Analytic continuation and Fourier uniqueness show that the two signed sets differ only by a translation.

A translation $c$ preserving the absolute set must be zero or $-2m_0$, $m_0=T/k$, by summing squares. In the second case $\operatorname{Re}(e^{2im_0t}K_E(t))=\operatorname{Re} K_E(t)$. If $m_0\ne0$, this forces $e^{im_0t}K_E(t)$ real by continuity. Thus reflection about $m_0$ already preserves the set and the translated set is just $-E$. This proves uniqueness up to simultaneous sign reversal. The weights attach unambiguously to the absolute values.


## 4. The rest of the first failing table

Write $x=(x_1,\ldots,x_k)$ with $x_k=s$, let $t$ be the last setting, $d=t-s$, and let $x^{(j)}$ be $x$ with position $j$ deleted and $t$ appended. Put
$$
             Q(d)=\langle h_s,R_t h_s\rangle .
$$
For given signs $\sigma_1,\ldots,\sigma_k$, take the joint probability for this prefix and last sign plus, minus the one with last sign minus. Subtract the same signed difference in the Markov prediction. Multiply the result by $4^k$. The answer is
$$
 |D(x)|^2 Q(d)+
   2\sum_{j=1}^k \sigma_j\,
       \operatorname{Re}\!\left[
          \overline{D(x)} D(x^{(j)})(\eta(d)-1)\right].                          \tag{5}
$$
To verify this, the state after $k$ answers has top component $2^{-k}(\prod_i\sigma_i) D(x)h_s$ up to the sign of reversing $k$ columns. The degree $k-1$ component consists of the $k$ possible single deletions, with the corresponding sign removed. Applying $R_t$ adds the column $t$ at the end in chronological order. The same reversal sign cancels. Every other term in the expectation stays as in the Markov prediction. This proves (5) and shows that it accounts for the *entire* table since the sum over the last sign is already known.

The constant and linear coefficients of the sign polynomial are measured by averaging it with weights $1,\sigma_1,\ldots,\sigma_k$ over the uniform list of signs. This refers to sums of **joint** probabilities, without conditioning on rare outcomes. The constant coefficient gives $Q$.

**The two-mode case.** Take $k=2$, $x=(u,s)$ and let $m_0=(e_1+e_2)/2$, $r=(e_1-e_2)/2$. Then the coefficient of $\sigma_2$ is
$$
       8p_1p_2\sin(r(s-u))\sin(r(t-u))\,
             \operatorname{Re}\big[e^{-im_0d}(\eta(d)-1)\big] .
$$
The last real factor cannot vanish for every $d$. If it did, the cosine law for the energy of $h$ minus $m_0$ would be that of $\pm m_0$. The energy would have to be in $\{0,T\}$. Simplicity and $h\perp g$ exclude zero and the remaining choice is exactly Markov. Thus the nonconstant part as a function of $u$ gives the frequency $|e_1-e_2|$. This distinguishes equal and opposite signs. Now (3) fixes $b$ away from a discrete set and hence everywhere.

**Complex phase.** For any $k\ge2$, fix the common sign convention. We know $D$ and $\operatorname{Re}\eta$. The $j=k$ coefficient in (5) gives the imaginary part of $\eta(d)$ wherever
$$
            \operatorname{Im}\{\overline{D(x)}D(x^{(k)})\}\ne0 .
$$
Such tuples exist and form a dense open set. Indeed choose $k-1$ equally spaced initial settings with small nonzero spacing. Every cofactor in the last column is nonzero by Vandermonde. The resulting sum of exponentials in the last date cannot lie on a real line through zero in $\mathbb C$. Otherwise its frequencies would be closed under negation, contrary to the single-sign property. Analyticity proves density. Continuity then fixes $\eta$ on the entire line, even for a nonanalytic competitor. Reversing all $e_i$ conjugates $\eta$. Fourier uniqueness and $T$ give the spectral probability $\mu$ of $H$ at $h$.

## 5. Completion and the ground question

After these reconstructions all possible models can be tested as follows. Use only the cyclic translation space of $h$, represented as $\mathcal K=L^2(\mu)$ with $h=1$ and the multiplication dynamics. This space is perpendicular to $V$ since $V$ is translation invariant. The compression $S$ of $R_0$ to $\mathcal K$ is a self-adjoint contraction with
$$
       S1=0,\qquad
       Q(d)=\langle e^{idx},S e^{idx}\rangle_{L^2(\mu)} .                         \tag{6}
$$
Here $x$ denotes energy. Test the reconstructed law in (5) for all signs and labels, the proper-subset exclusions, $\mu(\{0\})=0$ and (6). These are sufficient as well. At date zero use the prescribed exterior action including the swap with $1$. On $1^\perp\subset\mathcal K$ extend $S$ to a self-adjoint involution by
$$
        \begin{pmatrix}S&\sqrt{I-S^2}\\\sqrt{I-S^2}&-S\end{pmatrix}
$$
on that space and a copy, omitting the copy if the restricted operator is already an involution. Use any nonzero auxiliary energy on the copy. Translate the whole reflection. This gives exactly (5) and every shorter table. For an imposed label period, frequencies must respect the period and any auxiliary level can use a nonzero multiple of its fundamental frequency. Equation (6) is a finite positive-matrix test for finite support, with the usual linear sums of entries at equal energy differences. See [PAIRS](PAIRS.md) for the related compression problem.

Consequences for a compatible table on the **reachable** system are as follows.

* With an orientation fixed, a ground realization exists exactly if all $e_i>0$ and $\mu$ is concentrated on positive energies. Accumulation at zero is allowed. If orientation is free, also test the simultaneous reversal. This criterion is about the whole dynamics, beyond the spectrum of $Rg$.
* Subject to the same positive conditions, a ground is forced for every completion in that orientation exactly if the restriction of **every** feasible $S$ to $1^\perp$ is an involution. If even one fails, a nonzero defect reaches the extra sector in the construction. It can be put at a negative energy. If all succeed, the feasible restriction is unique by strictness of the norm of the midpoint on any vector where two isometries differ. Its isometric action leaves no further reachable space. The whole reachable system is then fixed. More generally this last uniqueness test for the apparatus applies without positivity. When a defect exists, changing the auxiliary energy changes the reachable dynamics. These claims use reachability from $g$ under all translated tests. It contains $V$ and the orbit of $h$ by (1) and the nonzero determinants.
* If $\mu$ is concentrated at one energy $A$, (6) is trivial, the reachable dimension is $2^k$, and the last level has moved from $T$ to $A$. Thus (7) of [MARKOV-DEPTH](MARKOV-DEPTH.md#4-a-clock-that-fails-exactly-one-question-later) understates what all the records at this same depth reveal. The repeated-setting surplus by itself sees only $|A-T|$ once the signs are known. The other schedules reveal the side of $T$ too.

**Example.** With $k=4$, positive frequencies $1,2,4,8$ and arbitrary positive weights, move the last level from $15$ to $16$. A complete four-answer table admits both all-positive and mixed-sign interpretations. The five-answer table determines the ground-clock interpretation up to simultaneous conjugation, even among competitors of unbounded dimension. Moving to $15+\varepsilon$ for arbitrarily small positive $\varepsilon$ has the same identifiability property. Taking $\varepsilon=0$ loses it even with infinitely many observations.

## 6. Connections and evidence

Determinants of Gram kernels, the difficulty of recovering their phases, and the connection with fermionic states have a long history. See [Olshanski](https://arxiv.org/abs/2002.10723), [equivalent symmetric determinantal kernels](https://arxiv.org/abs/1905.08162) and [principal minor equivalence](https://arxiv.org/abs/2410.01961). The use of three-point information in phase recovery is also established, for instance in [particle interferometry](https://arxiv.org/abs/nucl-th/9701023) and [incoherent imaging](https://arxiv.org/abs/2312.12168). The compression and dilation in (6) are standard operations.

The candidate contribution is the derivation of a single unknown last vector from the truncated binary law, the product measurement (3), the extraction of both phases and the resulting ground criterion. This is a restricted inverse problem, with no claim of priority. [The independent matrix calculation](verification/markov_depth.py) checks (3) and every sign coefficient of (5) on finite examples for $k=2,\ldots,6$, including additional space with nonzero compression. Those examples do not prove the general uniqueness theorem.

