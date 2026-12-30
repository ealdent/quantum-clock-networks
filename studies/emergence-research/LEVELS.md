# How many additional levels defeat linear recovery?

**For a pure clock with $d\ge3$ occupied energies in generic position, the answer is $d-1$.** With three occupied levels and 14 generic readings, every pure rival with at most four levels and bounded energy variance has timing error at most a constant times the error in the overlap probabilities. Five levels can make this ratio unbounded, even with energy variance approaching that of the true clock. The distinction concerns *occupied, distinct* energy levels. Degeneracies within one energy do not matter.

## 1. Statement

Work in the calibrated compact date region of [TAILS](TAILS.md), containing a neighborhood of the true dates $T$. Use pure states, positive populations at the true energies $a_1,\ldots,a_d$, and exact expected transition probabilities as the target. Assume the $d-1$ differences $a_i-a_1$ for $i>1$ are rationally independent. Thus $F=\{a_i-a_j\}$ has $D=d(d-1)+1$ elements. Use $n\ge 2D$ generic readings as there. We need the line, independence, derivative and nonzero tangency tests, with no real square test at zero.

For any fixed finite bound on the second moment of the comparison spectrum, there is a constant $C$ such that
$$
 \|S-T\|_\infty\le C\|G_{\rm rival}-G\|_{\max}
 \quad\text{whenever the rival pure clock occupies at most } 2d-2
 \text{ distinct energies}. \tag{1}
$$
There is no lower bound on its populations and no upper bound on the energies themselves. The upper result works with a bound on **any positive moment** of the gaps. More generally it works with uniform tightness, meaning that uniformly over the rivals, the probability of a gap exceeding $R$ in absolute value tends to zero as $R\to\infty$.

With any fixed positive slack in the variance budget, (1) fails already for $2d-1$ levels. Indeed in [TAILS, section 2](TAILS.md) the choice of energy origin makes the lowest $f_j$ zero, so its shifted fraction is exactly zero. All remaining $d-1$ levels split. For large $k$ the new energies are distinct and the ratio diverges along simultaneous returns. The stronger rate formula there therefore applies to the rivals with at most $2d-1$ levels as well. The lower example works even if only tightness is required.

## 2. The energy geometry

Translate the origin freely. Represent $a_i-a_j$ formally by $\mathbf e_i-\mathbf e_j$ in the integer lattice of vectors of coordinate sum zero. Rational independence makes this mapping injective. Two distinct nonzero roots $\mathbf e_i-\mathbf e_j$ and $\mathbf e_k-\mathbf e_l$ have a difference in the root set if and only if $i=k$ or $j=l$. This follows by canceling a positive with a negative coordinate in the difference.

Consequently, any set whose pairwise differences belong to $F$ is a translate of a subset of the true energies or of their negatives. Subtract one member. The other members are nonzero roots with a common first index or a common second index. For instance if two have the same first index and different second indices, each further root must agree in its first index with both. A set generating all of $F$ must have at least $d$ members by counting distinct nonzero differences. It therefore has exactly $d$, and **no additional distinct point** can have differences in $F$ from all of these.

This argument also works for phase vectors in the following precise sense. Write $y_a=z(T,a)$, normalized to be one at port 0. If a vector $y$ satisfies $y\overline{y_{a_j}}\in\{y_f:f\in F\}$ componentwise for every $j$, it equals some $y_{a_i}$. First use any one of the conditions to write $y=y_b$ for a real $b$. The map $b\mapsto y_b$ is injective by the two-date independence test. Now apply the preceding maximality result to $b$.

## 3. Proof of the linear bound

Suppose (1) fails. Take a sequence of positive residuals $\delta\to0$ with $\|S-T\|/\delta\to\infty$, using compactness and excluding exact alternatives by [RECOVERY](RECOVERY.md). Pass to subsequences throughout. Pad the lists with zero probabilities if necessary. Let $b_j$ and $q_j$ be the competing energies and populations, varying along the sequence. Write $y'_j=z(S,b_j)$.

**The levels carrying positive limiting weight.** Take limits of all populations and all phase vectors. Translate by one energy with positive limiting population, resetting that phase to $\mathbf1$. Every other energy of positive limiting population is bounded since its gap from the reference has probability bounded below and the gap laws are tight. Pass to limits of those energies and the dates. The remaining levels drop out of the limiting comparison matrix. By exact recovery the limiting dates are $T$ and the limiting comparison spectrum equals the true one. The preceding geometry therefore gives precisely the true set of limiting energies after translation and, if necessary, reflection. From here on set $a_1=0$. Both operations preserve the entire table. For each $i$ select one representative $j(i)$ with positive limiting weight and limiting energy $a_i$. Choose a common translation at each step so the first representative has energy $a_1$ exactly.

**A weak level must approach one of the same phase vectors if it matters.** Pass to limits in $[0,\infty]$ of $q_j/\delta$. Discard all indices with bounded ratio. They change the table by $O(\delta)$ in total since their number is bounded. For every remaining $j$ and every representative $j(i)$,
$$
 q_j q_{j(i)}\,\rho(y'_j\overline{y'_{j(i)}})^2=O(\delta).
$$
This follows by positivity from $Q(G_{\rm rival})=O(\delta)$ in [STABILITY, section 3](STABILITY.md). Thus each limiting ratio lies in $W$, hence on a true phase line. The phase-vector maximality result gives a unique limiting group $g(j)$ with $y'_j\to y_{a_{g(j)}}$.

There is quantitative control as well. Every representative has
$$
 \|y'_{j(i)}-y_{a_i}\|=O(\sqrt\delta).
$$
For $i\ne1$, compare it to the first representative and use the linear lower bound for $\rho$ near each nonzero phase line from [TAILS, section 4](TAILS.md). The first representative is exactly constant. Next compare any retained $j$ to a representative of a *different* group. Its limiting gap is nonzero, so the same argument and the estimate just obtained give
$$
 q_j\,\|y'_j-y_{a_{g(j)}}\|^2=O(\delta). \tag{2}
$$
This step avoids the weaker quadratic control near zero frequency.

**Two groups have no extra member.** Each of the $d$ groups contains a representative. There are at most $d-2$ further retained members. Choose two singleton groups $i,l$ and put $w=a_i-a_l\ne0$. Exactly one retained ordered pair has this limiting gap because all nonzero true gaps are distinct. Its current frequency $u=b_{j(i)}-b_{j(l)}$ tends to $w$ and its weight is bounded away from zero.

For every other retained pair the test $R=L H_w$ vanishes to second order around its limiting phase vector. Both $B y_f$ and $\ell_w y_f$ are zero for $f\ne w$. Equation (2) and the triangle inequality on the unit torus show that their total weighted contribution to $R$ is $O(\delta)$. Since $R(G)=0$, the singled-out pair itself must obey
$$
 R(V(S,u))=O(\delta),\qquad Q(V(S,u))=O(\delta).
$$
On the bounded neighborhood of $(T,w)$, [the compact Taylor estimate](STABILITY.md) gives
$$
 A_w(V(S,u))\,\|S-T\|\le C_1(\delta+\|S-T\|^2).
$$
The coefficient tends to one. Absorb the square term to obtain the contradiction.

## 4. What could be measured

The argument identifies the comparisons that protect the reconstruction. A nearly empty level at a remote energy can affect one group to first order. To conceal a change in the dates it has to participate in contaminating every nonzero gap. Leaving just two groups clean protects their mutual gap. This depends on positivity, purity and the nonrepetition of the true gaps. It does not follow from a count of free parameters.

An experiment testing this distinction would need an independent upper bound on occupied energies or on high-energy populations, and enough repeated comparisons to resolve the small changes in the table. An arbitrarily small population is still an occupied level in (1). The result gives no finite-shot dimension witness. The continuous version is in [PROFILE](PROFILE.md). It replaces the exact level count by a bound on the total population beyond the largest $2d-2$ populations.

## 5. Priority boundaries

Reconstruction of a point set from its differences and sparse Fourier phase retrieval are established subjects. [Ranieri, Chebira, Lu and Vetterli](https://arxiv.org/abs/1308.3058) treat uniqueness, repeated differences and exceptional configurations. Rational independence here is stronger than absence of repeated gaps and excludes those exceptional cases. The lattice argument in section 2 is an elementary special case of point reconstruction. [Eldar, Liao and Tang](https://arxiv.org/abs/1707.03378) study self-calibration with unknown per-sensor factors and continuous spectral locations on a uniform array. Here a single unknown time shift at each port produces a *different* factor for each spectral line. [Chen and Yang](https://arxiv.org/abs/2506.09436) account for the energy consumed by operations in metrology. A moment restriction on a static model is a different physical budget.

The proposed new conclusion is the $2d-1$ threshold for stability of the **dates** against weak additional levels. The upper proof uses the product weights of pure-state comparisons in an essential way. It establishes a statement about reconstructions with the indicated priors, without attributing a physical time orientation to the table.

