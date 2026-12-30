# When two questions suffice

There are three distinct pieces of information in a pair experiment.

1. The distance between two settings comes from the **sum** of the two mismatch probabilities. It can determine time coordinates and the part of a ground clock visible to one question.
2. The probability of two yes answers adds a measurement of a positive operator on that visible space. Its values need not be even under a reversal of the lag.
3. The operator might be a genuine projection, or the visible part of a projection that sends some amplitude outside. This distinction determines whether the next answer can still be ambiguous.

The following are candidate results for exact, complete tables. They supply tests on the data without presuming an initial realization, give a sharp finite-spectrum criterion and exhibit a limitation of inspecting independent frequency pairs in continuous spectra.

## 1. From undated static pairs to a ground clock

Let a set $X$ of at least two readings have a common yes probability $0<p<1$. Supply symmetric pair numbers $M_{ij}$ with diagonal $p$. These can be obtained from static second moments of sums, as in [ERASED](ERASED.md), or from observed disagreements $d_{ij}$ by $M_{ij}=p-d_{ij}/2$. Put
$$
           K_{ij}=M_{ij}-p^2,\qquad m=p(1-p).
$$
Suppose different settings are separated by the mismatches. If only the numbers $M$ matter, one may first identify settings at zero distance when the kernel is positive. If further data distinguish them that quotient needs separate justification.

**Existence test.** The data are the complete orbit of a translated binary question on a pure **unique ground**, with a strongly continuous group, exactly when

* $K$ is positive semidefinite on every finite subset. Thus $\sqrt{d_{ij}}$ is the Euclidean distance between real Gram vectors of squared norm $m$.
* This metric space satisfies the [three intrinsic conditions](INTRINSIC.md#1-the-criterion) of path connectivity, transitivity of its symmetries and absence of a triod. If other tables are to share the shifts, require the symmetries to preserve those too, then check their additional realization conditions separately.
* A number calculated with no dates vanishes,
$$
          a=\inf_{\lambda}\sum_{i,j}\lambda_i K_{ij}\lambda_j=0,       \tag{1}
$$
where $\lambda$ ranges over finitely supported probability lists.

Without the simple-ground requirement omit the last test. In fact $a$ is the **forced squared mass of the centered vector at zero energy**, so the test measures an obstruction. The supplied data need only concern different settings. No history of occurrences is required if one has direct access to second moments.

**Proof.** In any such model write $P_t=U_t P U_t^*$, $U_t=e^{-itH}$, $H\ge0$, $U_tg=g$, and $v_t=P_t g$. Then $M_{st}=\operatorname{Re}\langle v_s,v_t\rangle$ by the mismatch identity. The centered vectors $v_t-pg=U_t(v_0-pg)$ give $K$. The metric is continuous along the orbit and shift invariant, so the intrinsic conditions follow. The norm squared of any convex average of centered vectors is at least the fixed component's squared norm. Average instead over $[-T,T]$. Each nonzero energy has multiplier $\sin(ET)/(ET)\to0$. Dominated convergence in the spectral integral gives convergence in norm to the fixed component. Each interval average is a norm limit of finite probability averages. This proves the mass claim. It is the mean ergodic argument in these variables.

Conversely the intrinsic result gives a time coordinate, unique up to affine changes and periods, with simultaneous shifts preserving the data. After choosing origin and unit the continuous positive definite function $K_{0t}$ is even and real. By [Bochner's theorem](https://www.math.ku.dk/bibliotek/arkivet/noter/fouan.pdf#page=109) and uniqueness, push its symmetric Fourier measure forward by absolute value. The resulting positive measure $\mu$ on $[0,\infty)$ satisfies
$$
    K_{0t}=\int\cos(tE)\,d\mu(E),\qquad \mu([0,\infty))=m .
$$
For a period $T$ the measure is supported on $2\pi\mathbb N_0/T$, by evaluating the cosine at $T$. Now take
$$
 V=\mathbb Cg\oplus L^2(\mu),\qquad z_t(E)=e^{-itE},\qquad
 v_t=pg+z_t,\qquad P_t=|v_t\rangle\langle v_t|/p .               \tag{2}
$$
Here $g$ is a unit vector and $U_t$ fixes $g$ and multiplies the second summand by $z_t$. The inner product is linear in its second slot. Since $\|v_t\|^2=p$ and $\langle v_t,g\rangle=p$, these are translated projections with $P_t g=v_t$. The preceding average proof gives $\mu(\{0\})=a$. This is a simple ground precisely when $a=0$.

Fourier uniqueness gives $\overline{\operatorname{span}_{\mathbb C}}\{g,v_t\}=V$. Moreover every ground realization has the same complex first-level Gram function,
$$
               F(t)=\langle v_0,v_t\rangle=p^2+\int e^{-itE}\,d\mu(E).
$$
Thus this part of the representation is canonical. An orientation change conjugates $F$. When the energy sign has **not** been assumed, real pairs alone cannot determine it. The construction folds the energy signs. [TWO-SIDED](TWO-SIDED.md) gives a test that uses additional probabilities.

## 2. Exactly what ordered pairs add

Assume $a=0$ from now on. Use the induced translations or an agreed full time group on a line or circle. Require shift invariance for all observed pairs. Let $B(t)$ denote the probability of yes at $t$ followed by yes at zero. The other three probabilities in order $+-, -+, --$ must be
$$
          p-B(t),\qquad p-2\operatorname{Re}F(t)+B(t),\qquad
          1-2p+2\operatorname{Re}F(t)-B(t).
$$
Also check single-test probabilities, normalization and repeated-label consistency. Put
$$
 u=v_0/\sqrt p,\quad W=V\ominus\operatorname{span}\{g,v_0\},\quad
 r_t=\Pi_W v_t,\qquad E(t)=B(t)-|F(t)|^2/p.
$$
All these inner products are known. In particular,
$$
             \langle r_s,r_t\rangle
 =F(t-s)-p^2-\overline{(F(s)-p^2)}(F(t)-p^2)/m.                   \tag{3}
$$

**Complete pair criterion.** The entire table is possible if and only if, for every finite list of lags and arbitrary real signed coefficients,
$$
       \sum_j\alpha_j E(t_j)
       \le \operatorname{Tr}\left(\sum_j\alpha_j |r_{t_j}\rangle
                                      \langle r_{t_j}|\right)_+. \tag{4}
$$
The right side means **sum of positive eigenvalues**, computed in a finite span using (3). This includes both $0\le E(t)\le\|r_t\|^2$ and constraints between different lags. A separate spectral completion of every pair independently is insufficient.

To prove it, compress any seed projection to $V$. The compression $A$ fixes $u$ and kills $g-v_0$, so it is exactly
$$
    A=|u\rangle\langle u|+C,\qquad
    0\le C\le I_W,\quad C=0\ \text{on } W^\perp\cap V.
$$
Consequently $E(t)=\langle r_t,C r_t\rangle$. Conversely any such **effect** (positive operator bounded by the identity) has a projective extension on $V\oplus V$,
$$
             P=\begin{pmatrix}
                   A&\sqrt{A-A^2}\\
                   \sqrt{A-A^2}&I-A
                \end{pmatrix}.                                  \tag{5}
$$
The second summand can have any strictly positive energy compatible with the group, such as $2\pi/T$ on a circle. Since $(A-A^2)g=0$, $Pg=v_0$ as required. These projection blocks are standard two-subspace geometry. See [Halmos, Two Subspaces](https://doi.org/10.2307/1995288).

The interval of effects is convex and compact in the weak operator topology by viewing it as a closed set of bounded matrix entries in a compact product. Each evaluation on $r_t$ is continuous there. If no effect matches the table, compactness already rules out some finite list. Separating its target vector from the compact convex image gives a violating real linear combination. Maximizing the combination over effects puts unit weight on the positive spectral subspace and zero on the negative one. This proves (4), including sufficiency in infinite dimension.

## 3. A test for all future questions

Let $\mathcal C$ be the nonempty set of effects from section 2. Assume no fixed dimension or further constraints on hidden levels.

> All later record probabilities are determined if and only if $\mathcal C$ consists of **one projection**.

Indeed for a vector $x\in V$ the squared norm that the seed sends outside $V$ is $\langle x,(A-A^2)x\rangle$. If the effect is a projection, the seed preserves $V$, and so do all its translates. All histories are then computed there. If an admissible effect is nonprojective, the vectors $v_t$ and $g$ span densely, so some $v_t$ has positive leakage. This already permits different probabilities at depth three by [PREDICTION, section 3](PREDICTION.md#3-why-a-new-direction-can-be-read-one-test-later). If there are two distinct admissible effects $C_1,C_2$, their average is nonprojective since
$$
 \bar C-\bar C^2 =
 \tfrac12(C_1-C_1^2+C_2-C_2^2)+\tfrac14(C_1-C_2)^2 .
$$
Thus even finding a flat realization, meaning the second measurement stays within $V$, is insufficient. For exact **ranges** of the next prediction see [NEXT](NEXT.md).

Two useful special cases follow.

* Saturation of the lower bound $E(t)=0$ throughout an open interval implies $C=0$. In fact $C^{1/2}z_t=0$ there. Pair this identity with any vector. Each function is the continuous boundary value of a bounded holomorphic Fourier integral in the lower half-plane, so reflection through the zero interval and analytic uniqueness give zero everywhere. Use density. The upper saturation $E(t)=\|r_t\|^2$ similarly forces $C=I_W$.
* If there are precisely two distinct excited energies of positive weight, $W$ is a single complex line. One nonzero $r_t$ suffices to learn its scalar effect. Any strictly intermediate scalar gives a **unique nonprojection** and hence still leaves a range of three-test predictions.

## 4. Exactly which finite spectra guarantee prediction from pairs?

Fix the entire first-level data, with $r$ visible excited energies $0<E_1<\cdots<E_r$ and positive amplitudes $a_i=\sqrt{\mu(\{E_i\})}$. Use the orthonormal eigenbasis, so $z_t=(a_i e^{-itE_i})_i$ and $W=a^\perp$ in the excited space. Extend effects by zero on $a$.

**Finite-spectrum theorem.** The following are equivalent.

1. Every flat model with these first-level data has all future answers fixed by its ordered pairs, against even unrestricted-dimensional competitors with a simple ground.
2. The real linear map $H\mapsto (\langle z_t,H z_t\rangle)_t$ is injective on self-adjoint matrices satisfying $Ha=0$.
3. All **positive differences of visible excited energies** are distinct.

The ground level itself is omitted from condition 3. An energy missing from the centered spectral measure is also omitted. Coincidences involving only those missing levels do not affect the test.

**Proof.** Write $D=\operatorname{diag}(a_i)$ and $M=DHD$. Then $M$ is Hermitian with zero row sums. The measured function is the sum of $M_{ij}e^{-it(E_j-E_i)}$. Distinct positive differences recover every off-diagonal entry by Fourier coefficients, including the imaginary parts. The row sums then recover each diagonal. This proves $3\Rightarrow2$ and section 3 gives $2\Rightarrow1$.

For a repeated difference $E_j-E_i=E_l-E_k>0$, $(i,j)\ne(k,l)$, form
$$
 b_{ij}=e_i/a_i-e_j/a_j,\qquad
 H=b_{ij}b_{ij}^*-b_{kl}b_{kl}^* .                                 \tag{6}
$$
It kills $a$ and is invisible, since each term has value $2-2\cos((E_j-E_i)t)$. The two directions are independent, so $H$ has one positive and one negative eigenvalue. Take $C$ the projection on its negative eigenline. Then $C+\epsilon H$ is a nonprojective effect with the same table for any $0<\epsilon<1/\|H\|$. Equation (5) realizes it, disproving 1. This proves necessity for a guarantee over all flat models. Certain specific models remain uniquely identifiable at highly resonant spectra, including both saturations in section 3.

More generally for **any** spectral measure the equivalence between 1 and 2 holds with bounded operators. A nonzero invisible self-adjoint operator must have both signs by cyclicity. Take its negative spectral projection and perturb as above. This is a statement about all possible effects on the visible space. It does not claim all operators have integral kernels.

**Example of flat and nonflat completions together.** For energies $1,2,3$ and equal $a_i=\sqrt{m/3}$, take the two effects projecting on $(e_1-e_2)/\sqrt2$ or $(e_2-e_3)/\sqrt2$. Both are flat, and give
$$
 E(t)=\frac m3(1-\cos t).
$$
Their average is nonflat. For either line, the same one- and two-test data are thus insufficient even though the line itself needs no extra levels. [THREE](THREE.md) also gives a sharp example with the competing dimensions and ranks fixed.

**Number of missing real parameters.** Let $e=\binom r2$, $q$ be the number of distinct positive gaps, and $s$ the dimension, modulo constants, of the real functions $f$ on the excited energies satisfying
$$
        f_j-f_i=f_l-f_k\quad\text{whenever}\quad E_j-E_i=E_l-E_k.
$$
These are the additive relations used in Freiman homomorphisms of order two. The dimension of the real linear kernel in 2 is
$$
               \boxed{\,2(e-q)-r+1+s\,}.                         \tag{7}
$$
The real parts of the upper entries have one zero-sum constraint per gap. Diagonal entries are fixed by row sums and their total is then zero. This contributes $e-q$. The imaginary parts have those $q$ constraints and zero signed incidence sum at every vertex, of rank $r-1$ on the complete graph. The intersection of the two row spaces is exactly the space of gradients constant within each gap class, of dimension $s$. This proves (7). The count measures ambiguity before positivity constraints at the boundary. It is attained locally within the effect interval at $C=I_W/2$. An arithmetic progression with $r\ge2$ has $s=1$ and $(r-2)^2$ missing real parameters.

These results use well-known frequency counting. [Merkel et al.](https://arxiv.org/pdf/0912.2101#page=2) show how one unitary orbit loses diagonal information and when distinct phases resolve the off-diagonal part. [Ranieri et al.](https://arxiv.org/abs/1308.3058) study collisions for sparse autocorrelation phase retrieval. [Pellonpää](https://arxiv.org/abs/quant-ph/0108105) treats phase observables via positive phase matrices. Here the condition $Ha=0$ is forced by the same projection having prepared the earlier yes vector. It restores the missing diagonal, and a residual kernel has a direct consequence for full temporal prediction. The covariance group and admissible operator class also differ from [informational completeness for phase-space observables](https://arxiv.org/abs/1204.3188).

## 5. Continuous spectra can hide what independent pairs cannot see

There is an infinite-dimensional version with an unexpected qualification. In one example, **almost every frequency pair has a unique difference**, even among all pairs in the support. Every Hilbert–Schmidt perturbation is identifiable. Nonetheless two different projections and a nonprojection give identical data. Here is a class with its full bounded-operator kernel.

Choose a compact Cantor set $S\subset(1,1.1)$ whose distinct elements are rationally linearly independent. One construction recursively replaces intervals by two disjoint subintervals each. At step $n$ avoid the first $n$ nontrivial integer linear relations on all tuples of distinct current children. Finite unions of proper hyperplanes cannot fill an open box of choices of centers, so take small closed intervals around the chosen centers, of length at most $2^{-n}$. Every finite tuple of distinct limit points eventually lies in distinct children. Use a nonatomic full-support probability $\nu$, for instance equal branching weights. This type of set avoidance is classical. See [Mycielski](https://doi.org/10.4064/fm-55-2-139-147).

Fix distinct positive **integer** multipliers $k_1,\ldots,k_r$ and weights $a_i>0$ with $\sum a_i^2=m$. On
$$
       L^2(S,\nu;\mathbb C^r),\qquad
       z_t(x)_i=a_i e^{-itk_i x}
$$
we have exactly the prior spectral model with measure $\sum_i a_i^2(k_i\cdot)_*\nu$. Distinct bands $k_i S$ are disjoint by independence. Use $W=z_0^\perp$ in this space.

**Claim.** The invisible bounded self-adjoint operators killing $z_0$ are exactly the multiplication operators
$$
 (H\psi)(x)=H(x)\psi(x)
$$
where $H(x)$ is any essentially bounded measurable choice from the finite kernel of section 4 on multipliers $k_i$ and weights $a_i$. In particular all flat models have unique predictions exactly when the positive differences of the multipliers are distinct. This includes continuous examples with an injective measurement even for all bounded effects.

**Proof of localization.** For distinct base points $x,y$ a difference $k_i x-k_j y$ specifies the two labeled frequencies uniquely. Rational independence forces equality of the coefficient of each base point separately. A difference at a single base point cannot equal it. Partition the Cantor set into a finite number of clopen pieces. Fix two disjoint pieces $A,B$ and two bands $i,j$. The difference set
$$
                        k_i A-k_j B
$$
is compact and disjoint from the union of the other ordered block differences. In particular it is separated by positive distance. Choose a smooth compactly supported function $\chi$ equal to one on this set and zero on every other block difference. Take a rapidly decaying Fourier kernel $h$ with $\int h(t)e^{it\omega}dt=\chi(\omega)$.

If $H$ is invisible, integrate $h(t)\langle z_t,H z_t\rangle$. Only the selected block remains, giving
$$
                  0=a_i a_j \langle 1_A e_i,H\,1_B e_j\rangle .
$$
This argument does not assign a pointwise kernel to $H$. Approximate the frequencies by step functions taking actual values in each block, use the finite expansion there and pass to the limit by strong convergence and the bound $m\|H\||h(t)|$. Refine the clopen pieces. Locally constant functions are dense, so $H$ cannot transport amplitude between any two disjoint pieces. It commutes with all clopen cutoffs.

In the constant-vector basis form the columns $H e_j$ as measurable vector functions. Commutation proves the pointwise multiplication formula on locally constant inputs. The norm bound extends it to all inputs. For detail, for each constant vector $v$ the inequality $\int_A\|(H v)(x)\|^2d\nu\le\|H\|^2\|v\|^2\nu(A)$ extends from the clopen algebra to all Borel sets by a monotone class argument. A countable dense family of $v$ gives the essential bound. Self-adjointness and $H z_0=0$ hold pointwise almost everywhere.

Finally the nonzero finite multiplier differences $g$ have pairwise disjoint compact images $gS$, also disjoint from zero. Fourier uniqueness therefore sets each sum $\sum_{k_j-k_i=g} a_i a_j H_{ij}(x)$ to zero almost everywhere. The diagonal sum then vanishes pointwise by $H(x)a=0$. Conversely these equations make the integrand zero fiber by fiber. This proves the claim.

**Counterexample to the independent-pair test.** Take multipliers $1,2,3$ and equal weights. Under the product spectral measure, two independently drawn base points agree with probability zero. Thus the unique-difference property above holds almost everywhere. Yet the two projections in the finite example can be used at every base point. Their midpoint is again nonprojective. No nonzero multiplication operator of this type is compact. On a positive-measure set some fixed unit input has image norm bounded below, and a nonatomic set splits into infinitely many disjoint pieces. Normalized inputs on these pieces have images separated in norm. Thus even checking all **compact** perturbations would miss the ambiguity. Products of independently sampled frequencies assign zero weight to the very correlations that permit the two models to disagree.

**More general sufficient conditions.** The same localization proof gives injectivity for any compact support on which the ordered nonzero difference map is one-to-one. Such a support has no intervals, hence clopen partitions of arbitrarily small mesh. The remaining diagonal multiplier kills the constant. Conversely any nonzero overlap between translated masses on more than a single pair can produce ambiguity. For example, let $\eta$ be a positive measure supported on a small interval $A$, both $\eta$ and its translate by $h\ne0$ dominated by $\mu$, and $A$ disjoint from $A+h$. If $\eta$ is not a point mass take a nonzero bounded real mean-zero $w$ for $\eta$. The bounded quadratic form
$$
              \int_A w(x)|f(x+h)-f(x)|^2\,d\eta(x)
$$
kills constants, is nonzero and vanishes on every $z_t$. This applies to any spectrum with an absolutely continuous part of positive mass, using small translations of a bounded positive-density set and restricting to a short interval with positive overlap. It is not a complete classification of arbitrary singular measures.

## 6. Stability limits

Exact recovery of an effect can be discontinuous in operator norm even from uniform all-lag estimates. On any infinite spectral space here choose sets of arbitrarily small positive mass supporting at least two independent functions. A unit vector $b$ supported there and perpendicular to $z_0$ gives a projection of norm one, yet its contribution $|\langle b,z_t\rangle|^2$ is at most that mass for **all** $t$. Compare with the zero effect. This says nothing by itself about the distinguishability of a fixed finite number of subsequent answers.

[Computational checks](verification/pairs.py) cover (7), resonant perturbations, effects and pair realizations. The compact Cantor spectrum arguments are analytic. The new claims are conditional mathematical results. There is no inference that the world supplies the visibility, energy sign or complete data assumed here.

