# When an energy promise saves measurements

The [ordinary-record calibration](MARKOV-ROBUST.md) has a short version. It uses the absence of states at *particular* energies. A lower bound on the entire level spacing of the device is unnecessary. Throughout, zero is the energy of the preparation $g$. We use $Q$ for the nonnegative sum of residual squares in that note, $\eta=\sqrt Q$. The fixed normalization by the bit encoder only changes constants. The symbols $O(\ )$ are uniform over devices.

## 1. Approximate energy assignments

Include zero as one of the $2k$ anchor dates, using translation invariance. Write $A_i,B_i$ for the actual combinations $D(v)$ corresponding to the cosine and sine axes of plane $i$. Define
$$
             D_i=\tfrac12(A_i+i B_i),\qquad
   R_s=\sum_i\sqrt{p_i}(e^{-i\omega_i s}D_i+e^{i\omega_i s}D_i^*)
                            \quad\text{at anchors }s.                               \tag{1}
$$
This is an exact expansion at the anchors irrespective of the score. All these operators have uniformly bounded norm. Test I and bilinearity give the canonical anticommutation relations
$$
 \{D_i,D_j\}\simeq0,\quad\{D_i^*,D_j^*\}\simeq0,\quad\{D_i,D_j^*\}\simeq\delta_{ij}I      \tag{2}
$$
when applied to any product on $g$ of length at most $d_0-3$, with vector error $O(\eta)$. We count $D_i$ and $D_i^*$ as one factor each. At $d_0=2$ we have no such estimate.

Assign $+\omega_i$ to $D_i$ and $-\omega_i$ to $D_i^*$. Let $z$ be any such product on $g$ of length at most $d_0-1$, with assigned sum $a$. By [the translated product estimate](MARKOV-ROBUST.md#3-turning-the-measurements-into-an-approximate-action), the integrated squared error of $U_tz$ from $e^{-iat}z$ is $O(\eta^2)$. Hence, with $E_H$ the spectral measure,
$$
        \int\min(1,|x-a|^2)\,d\langle z,E_H(x)z\rangle=O(\eta^2),\qquad
        \|U_t z-e^{-iat}z\|\le C(1+|t|)\eta .                                        \tag{3}
$$
This uses the [scalar translation estimate](RETURN-DELAY.md#1-the-translation-estimate). In particular the vector outside any fixed neighborhood of $a$ is $O(\eta)$. For any finite set of assigned sums choose narrow disjoint bands about the **distinct** sums. Products with distinct sums have inner products $O(\eta)$, by projecting onto the bands. Products with equal sums are allowed to overlap. No condition on the multiplicities in the other bands is implied.

## 2. Which sign creates a particle?

We want to choose one sign for each mode so the **opposite** operator takes $g$ to a vector of norm $O(\eta)$. With ground preparation, take $d_0=k+1$. Every $D_i^*g$ already has this bound by (3) since its assigned energy is strictly negative. Other vectors at energy zero are harmless.

With a simple prepared energy separated by $\gamma>0$ on both sides, take $d_0=\max(3,k+1)$. For one index put $u=D_i g$, $v=D_i^*g$, $\alpha=\|u\|^2$, $\beta=\|v\|^2$. At assigned energy zero, (3) forces
$$
       D_i^*u=\alpha g+O(\eta),\qquad D_i v=\beta g+O(\eta).
$$
We use that projection onto the zero band is projection onto $g$. Also $\alpha+\beta=1+O(\eta)$ and $D_i u,D_i^*v=O(\eta)$ by (2).

**At least three frequencies.** Use (2) on $u$. This gives
$$
           u=D_iD_i^*u+D_i^*D_i u+O(\eta)=\alpha u+O(\eta).
$$
Similarly $v=\beta v+O(\eta)$. For the smaller of $\alpha,\beta$ the coefficient left after subtraction is bounded away from zero at small error. Hence the smaller vector has norm $O(\eta)$.

**One frequency.** Apply the actual unitary reflection $R_0=D_1+D_1^*$ to $u$ and $v$. We get $\sqrt{\alpha}\le\alpha+O(\eta)$ and $\sqrt{\beta}\le\beta+O(\eta)$. Again the smaller vector has norm $O(\eta)$.

**Two frequencies.** The argument for three frequencies would require a fourth answer. There is a measurable replacement using just three, proved in [the signed correlation test](MARKOV-TRIPLE.md). First, (3) gives $\langle u,v\rangle=O(\eta)$. Apply $R_0$ to both vectors. Their components on $g$ give $p_i\alpha\beta+O(\eta)$ in the inner product. The remaining nonnegligible components have assigned sums $\omega_i\pm\omega_j$ on one side and $-\omega_i\pm\omega_j$ on the other, $j\ne i$. All sums on opposite sides are distinct and nonzero. Equations (1)–(3) thus give $\alpha\beta=O(\eta)$. The smaller vector may so far have norm of order $\sqrt\eta$.

For this row only, use the added signed statistic $F$ of [MARKOV-TRIPLE](MARKOV-TRIPLE.md). If $\delta$ denotes the largest of the two smaller norms, that argument proves
$$
               c\delta^2\le KQ-F,\qquad KQ-F\ge Q                                    \tag{4}
$$
for positive finite design constants. Thus with $\eta'=\sqrt{KQ-F}$ the smaller-vector bound becomes $O(\eta')$. Equivalently use the two explicit statistics $Q,F$ separately and $\eta'=\sqrt{Q+|F|}$, changing the constant. This second procedure avoids having to select $K$. For all other rows write $\eta'=\eta$.

In every case henceforth exchange $D_i,D_i^*$ if needed, denoting the chosen raising operator by $D_i$ and its assigned signed energy by $e_i$. Thus
$$
                      \|D_i^*g\|=O(\eta') .                                         \tag{5}
$$
At large errors the probability result is trivial after increasing the constant. The short-depth proof only needs these constructions in a fixed small-error regime.

## 3. Why the last layer costs no further question

Use the reference $\bigwedge\mathbb C^k$ with vacuum $\Omega$, creation operators $c_i$, energies $e_i$, translation $T_t$ and reflections
$$
            \Gamma_s=\sum_i\sqrt{p_i}(e^{-ie_i s}c_i+e^{ie_i s}c_i^*).
$$
Define $L_0$ on the orthonormal basis of ordered creation products on $\Omega$ by sending them to the same ordered products of the chosen $D_i$ on $g$. This bounded map sends $\Omega$ to $g$. We allow different basis vectors to have the same assigned energy. Equation (3) alone gives
$$
                      \|U_t L_0-L_0 T_t\|\le C(1+|t|)\eta
$$
since each basis word has length at most $k$. To apply a reflection at an anchor to a basis word below top degree, use (1), permute creation operators into order, cancel squares and move annihilation operators right until they contract with a creator or reach the vacuum. Every application of (2) has at most $k-2$ operators to its right. The final term ending with an annihilation operator costs $O(\eta')$ by (5). At $k=1$ only the action on the vacuum is needed. There are only boundedly many operations at fixed $k$. Thus $E_s=R_s L_0-L_0\Gamma_s$ is $O(\eta')$ on all degrees below $k$.

On top degree use $E_s=-R_s E_s\Gamma_s$. The reference reflection sends that degree entirely to the preceding one. This proves the same bound at the top. Conjugate at zero by the translations and use the preceding translation estimate to get
$$
                       \|R_s L_0-L_0\Gamma_s\|_{\rm HS}\le C(1+|s|)\eta'
$$
for all $s$. [The block proof](MARKOV-ROBUST.md#4-how-6-controls-a-whole-adaptive-record) now gives the claimed total variation bound. It works for any choice of the signs, since the real inner products of the axes give the advertised $C$ independently of that choice.

**Exact case.** For the ground row the [finite interpolation argument](MARKOV-SETTINGS.md#2-why-the-same-filter-tests-unmeasured-operator-actions) extends the exact grid tests to all settings. It uses no simplicity. At zero error (3)–(5) follow from the exact energy assignments, including when the ground level is degenerate. The same finite grid works in the unrestricted row using the $2k+1$ depth and the [real-rank result](RECORD-RANK.md). For the exact simple row the zero-band argument needs only that exactly invariant vectors be multiples of $g$. The additional statistic is unnecessary at zero error. This explains why exact simplicity and a known quantitative gap have different implications at finite precision.

