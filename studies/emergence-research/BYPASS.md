# How much advance coordination can imitate the two-clock test?

The original [two-observer test](../frontiers/PAIRING.md) is powerful when the meters are independent of the clocks. This calculation asks what happens when that independence holds only approximately. **The answer depends on where we allow a memory to sit.** For the same complete four-setting, two-answer distribution the following are the proposed sharp costs. They measure quantum mutual information across the specified preparation boundary, in bits.

| Allowed stationary alternative | Information required for the 75%, 50%, 50%, 25% table |
|---|---:|
| Direct clock and meter pairs, separable across those pairs | **0.500000** minimum |
| Direct clock and meter pairs, arbitrary correlations | **0.377444** minimum |
| Controlled links and a later meter machine with an uncontrolled reference | **0.188722** infimum |
| Same machine with a two-level uncontrolled reference, separable across the boundary | **0.188722** infimum |

The first two values are attained. The last two can be approached with increasing finite controlled memory. They are not attained by any finite stationary resource. In particular the small reference in the last row need not carry a large number of possible energy values. Its correlation with the part that is turned is what matters.

This refines the project's [exact correlation-distance result](../frontiers/PAIRING.md#how-much-hidden-correlation-is-enough) with a different measure and a change of physical access. Mutual information is a preparation property. It is neither the number of invented detector outcomes nor the energy needed to run a detector. Operationally, without an independent bound on this correlation the table alone does not exclude a fully stationary construction.

## 1. Fix the boundary before assigning a price

Each site has a clock qubit and eventually a meter qubit, with energies $0,1$. A setting $a=0,1$ makes an energy phase turn by $a\pi/2$. Each site uses the detector
$$
 E_\pm=\tfrac12(I\pm C),\qquad C=|01\rangle\langle10|+|10\rangle\langle01|.
$$
All outcomes count. The family of target tables, including both individual outcomes $j,k\in\{-1,1\}$, is
$$
 P_v(j,k|a,b)=\frac{1+j k\,v\cos(\pi(a+b)/2)}4 . \tag{1}
$$
Thus $v$ is the difference of the two same-setting agreement probabilities. The independent coherent clock and meter pairs in the original experiment have $v=1/2$.

* **Direct.** The controlled side $X$ consists of the two clocks. $Y$ consists of the two meters. They have a common state before the switches, stationary under the sum of their energies. The clocks are turned. The meters pass directly to the local detectors.
* **With links.** Use the [reversible control protocol](../frontiers/PULSES.md). $X$ includes the clocks and every link the two settings turn. $Y$ is an additional resource at the meter machine, outside the turns. **We relax exactly the requirement that it be independent of $X$.** The input on $X,Y$ is stationary under the additive energy. The machine acts on the links and $Y$, cannot revisit the clocks and receives no extra setting signal. All its additional ancillas must be independent. Any further correlated input must be counted in $Y$. The cost ignores correlations *within* a side, so that the machine can exploit strong correlations between the clocks and their controlled links.

Use natural logarithms in the derivations and divide by $\log 2$ for bits. Write
$$
 I(X:Y)=D(\sigma_{XY}\Vert\sigma_X\otimes\sigma_Y),\qquad
 f(v)=\log 2-h((1+v)/2)=\tfrac12\sum_{\pm}(1\pm v)\log(1\pm v).
$$
Here $h$ is binary entropy in nats and $0\log0=0$. No randomness in the setting is correlated with the preparation.

### Allowing error

For worst-setting total variation error at most $e$ from the original table, replace $v$ in each cost function by $v_e=\max(0,1/2-2e)$. For error averaged over the four equally likely settings use $v_e=\max(0,1/2-4e)$. Necessity follows from the error in the difference of agreement probabilities. Sufficiency follows by constructing (1) at $v_e$. The mixed settings are exactly correct and each of the other two rows misses the original by $(1/2-v_e)/2$. At zero required contrast a product input suffices. These claims assume the calibrated gates and detector above. An independent operational bound on the change of each row from implementation errors can be added to the corresponding statistical tolerance for the lower bound. Equality for a particular gate-error model would require its own construction.

## 2. A lower bound for any links and any detector

Give equal prior probability to turning neither or turning both. The state presented to the rest of the experiment is $\sigma_0=\sigma$ or $\sigma_1=U_X\sigma U_X^\dagger$. The delayed clock turn commutes past meter preparation since the meter machine cannot touch the clocks. Both marginals are identical for the two states because $U_X$ is a common energy rotation at the handoff. Set $\bar\sigma=(\sigma_0+\sigma_1)/2$. The identity
$$
 I_\sigma(X:Y)=
 \underbrace{S(\bar\sigma)-S(\sigma)}_{\chi}
 + I_{\bar\sigma}(X:Y) \tag{2}
$$
is immediate. Guess the setting by the parity of the two outcomes, reversing the rule if necessary. Its error is $(1-v)/2$ for contrast of magnitude $v$. Binary conditional entropy and the Holevo bound imply
$$
 I_\sigma(X:Y)\ \ge\ \chi\ \ge\ f(v).
$$
One can instead compute the classical information of the binary agreement event directly. At fixed separation $v$ it is smallest for the two probabilities $(1\pm v)/2$.

**Why equality is impossible at finite size for $v>0$.** Equality forces $\bar\sigma=\sigma_X\otimes\sigma_Y$. Restrict each subsystem to the support of its marginal. The least total energy sector has positive weight $a$ in this product. Its two factors are the least occupied energy subspaces. Within this sector $U_X$ is scalar. Stationarity gives no coherences from this sector to the others. Thus the two states have an identical direct summand of weight $a>0$. On the complementary summand the agreement contrast must be $v/(1-a)$, and its Holevo quantity is at least $f(v/(1-a))$. The full Holevo quantity is at least $(1-a)f(v/(1-a))>f(v)$ by strict convexity. This argument uses simultaneous stationarity of the two sides. Equal marginals by themselves establish only the lower bound.

## 3. Direct pairs cost twice as much

For the four physical qubits the contrast without a processing step is twice the real part of
$z=\sigma_{00,11\,;\,11,00}$ by [the detector expansion](../frontiers/PAIRING.md). Map the $00$ and $11$ states at each source to the two logical values. Preserve their coherence, send each unused basis state by a separate Kraus operator to a diagonal output, and discard the unused label. This is a local channel at each source. It preserves $z$ and the additive symmetry, preserves separability when present, and cannot raise mutual information. In the resulting logical order $00,01,10,11$ the state has the form
$$
 \rho=\begin{pmatrix}
 r&0&0&0\\
 0&a&z&0\\
 0&z^*&b&0\\
 0&0&0&s
 \end{pmatrix}.
$$
A local phase makes $z\ge0$. Thus $2z$ is at least the required contrast. We give the bound at $v=2z$ and use monotonicity. Separability implies $rs\ge z^2$ by positivity of the partial transpose, in particular $r+s\ge v$.

Let $\tau=\rho_X\otimes\rho_Y$. Its two middle probabilities are $A=p(1-q)$ and $B=(1-p)q$ for the two local probabilities $p,q$ of logical zero. Let $D$ be the exchange of $01$ and $10$ supported on that block, zero elsewhere. Let $P$ project onto $00$ and $11$. For $t\ge0,\ u\ge0$ and $e^u\le\cosh t$, the following scalar partition bound holds:
$$
 Z=\operatorname{Tr}\exp(\log\tau+tD+uP)\le(\cosh t+e^u)/2. \tag{3}
$$
One may restrict all logarithms to occupied marginals. Positive contrast forces both logical marginals to be full rank.

To verify (3), put $L=\tfrac12\log(A/B)$. The middle trace is $2\sqrt{AB}\cosh\sqrt{t^2+L^2}$. The elementary bound
$$
 2\cosh\sqrt{t^2+L^2}\le
 (\cosh t+1)(\cosh L+1)-2
$$
follows from $\cosh\sqrt{x^2+y^2}\le\cosh x\cosh y$ applied at half the arguments, followed by the double-angle identity. For the latter inequality, expand in powers and use $\binom{2m}{2k}\ge\binom{m}{k}$. Thus, with $S=A+B$ and $R=2\sqrt{AB}$,
$$
 Z\le e^u(1-S)+S\cosh t-\tfrac12(\cosh t-1)(S-R).
$$
Since $(\sqrt A+\sqrt B)^2\le1$ by Cauchy–Schwarz, $2S-1\le S-R$. Together with $1\le e^u\le\cosh t$ this proves (3).

Nonnegativity of relative entropy to the normalized exponential gives
$$
 I(X:Y)\ge t v+u(r+s)-\log Z.
$$
For arbitrary states take $u=0$ and $t=2\operatorname{atanh}v$. This gives **$I\ge 2 f(v)$**. It is attained by taking
$$
 r=s=(1-v^2)/4,\quad a=b=(1+v^2)/4,\quad z=v/2 .
$$
Its eigenvalues are $(1+v)^2/4,(1-v)^2/4,(1-v^2)/4,(1-v^2)/4$. Its marginals are uniform. Embedding this state back on the physical pairs gives (1) exactly, since each single detector sign has zero mean and only $z$ contributes to their product.

For states separable across the two sources the exact answer for $0\le v\le1/2$ is
$$
 I_{\rm sep}(v)=
 \begin{cases}
 2 f(v) & v\le\sqrt2-1,\\
 \log2+\tfrac12(1-2v)\log(1-2v)+v\log v & \sqrt2-1\le v\le1/2.
 \end{cases} \tag{4}
$$
Above the transition use $t=-\tfrac12\log(1-2v)$ and $u=\log\sinh t$ in (3), together with $r+s\ge v$. Then $\sinh t\ge1$ and $(\cosh t+\sinh t)/2=e^t/2$. Take the limit for $v=1/2$. Both branches are increasing. Larger contrast is impossible in the separable class because $r+s\ge v$ and $a+b\ge v$. To attain (4), use $r=s=\max\{(1-v^2)/4,v/2\}$ and $a=b=1/2-r$. The common-phase average of two identical logical plus states has diagonal $1/4$ and exchange $1/4$. Give it weight $2v$ and complete the state with nonnegative diagonal entries. This is an explicit separable realization. The term ‘separable’ concerns the two sources. Entanglement between sites within a source is allowed.


## 4. How a controlled memory approaches the information bound

Put a reserve meter qubit on the controlled link at each site. Prepare the clocks $C$ and reserves $B$ in
$$
 |\Phi_+\rangle=\frac{|00\rangle_C|11\rangle_B+|11\rangle_C|00\rangle_B}{\sqrt2}.
$$
Each site has total energy one. Turning a clock and the corresponding reserve together multiplies this state by a scalar. If one reserve undergoes a phase flip the state becomes $|\Phi_-\rangle$. On these two alternatives the fixed local comparisons of clock and reserve agree with probability one and zero respectively, always with individually unbiased outcomes.

In addition the links contain two registers occupying a common label $j=1,\dots,N$ of energy $j$ at each site. Write $|j\rangle$ for the joint label $|j,j\rangle$. The uncontrolled qubit $Y$ has energies $2,0$ at $0,1$. The two vectors in every pair
$$
 |j,0\rangle,\quad |j+1,1\rangle,\quad 1\le j<N
$$
have the same total energy. Let $D_N$ exchange the vectors in each such pair and vanish at the two unmatched endpoints. The meter machine measures $(I\pm D_N)/2$ and flips one reserve on the negative result. It then delivers the reserves as the two meters. This measurement and the conditional flip conserve energy. The machine has no access to the clocks. Moving the clock turns to the beginning for the calculation gives the same answers even though the physical protocol places them at the end.

For **any** block state with real nonnegative pair coherences of sum $v/2$, this gives (1). The turning phase on label $j$ is $\exp(i\pi(a+b)j/2)$, so every pair contributes the same cosine. In fact the agreement formula holds for arbitrary real angles in place of the quarter turns.

Here is a separable initial resource for the two label registers together versus $Y$. Let
$$
 x_j=\sqrt{2/(N+1)}\sin\!\frac{\pi j}{N+1},\qquad
 B_N=\sum_{j=1}^{N-1}x_j x_{j+1}=\cos\frac{\pi}{N+1}.
$$
Start with the product of $\sum x_j|j\rangle$ and $(I+\gamma X_{\rm Pauli})/2$ on $Y$. Average their common energy phase to obtain a stationary mixture. Only the indicated pair coherences survive off the diagonal, with values $\gamma x_j x_{j+1}/2$. Choose $\gamma=v/B_N$ once $B_N\ge v$. This reproduces (1). The average can use a finite, sufficiently large set of equally spaced phases. Conditional on this phase the two sources are independent. Data processing from a classical copy of the phase on the controlled side gives
$$
 I(X:Y)\le\log2-h((1+\gamma)/2)=f(v/B_N)\ \longrightarrow\ f(v).
$$
The initial clock–reserve state is a factor wholly on the controlled side. It does not change this mutual information. This proves the last two infima. Sending the private random phase separately to the data collectors, or revealing the meter-machine sign, would constitute additional output data. The imitation concerns the stated answer table.

## 5. The cost of a finite controlled memory

We can sharpen the result when the outside system is exactly a qubit of gap two. Let $N$ bound the number of distinct **occupied total energies of $X$**, with arbitrary degeneracies, and allow arbitrary joint stationarity. Let $I_N(v)$ be the infimum for (1) under these conditions. The label construction uses precisely $N$ such energies. For fixed $0<v<1$ put $t_*=\operatorname{atanh}v$. In nats,
$$
 \boxed{\displaystyle I_N(v)= f(v)+
   \left(1-\frac{v}{t_*}\right)\frac{\pi^2}{2(N+1)^2}+O_v(N^{-3}).} \tag{5}
$$
The leading correction is the same even if $X$ and $Y$ must be separable. Section 5c supplies the additional construction. For the unrestricted case there is also an [exact solution at every finite size](FINITE.md). The bound on $N$ refers to one side of one particular division. It is not a count of the dimensions of all devices or of a resident's accessible clock states.

### 5a. The lower certificate

Write $q$ for the upper-energy population of $Y$, and $p_j$ for the masses of the occupied controlled energies. Arrange them into disjoint chains with successive gaps of two. In each matched total-energy sector the diagonal weights of the product of marginals are
$$
 A=q\,p_j,\qquad B=(1-q)p_{j+1}.
$$
The input coherence in this block can be a rectangular matrix $K$. Turning both switches changes its sign. The trace distance of the two inputs is $2\sum\|K\|_1$, at least $v$ by data processing.

It suffices for a lower bound to compress each such block to two dimensions. Preserve its two diagonal traces and make its off-diagonal entry $\|K\|_1$. This is a quantum channel on the block. Embed its two summands isometrically into $|0\rangle\otimes E$ and $|1\rangle\otimes E$, aligning the left and right singular vectors with the same basis of a common large $E$. Trace out $E$. Unmatched sectors become singletons. Keep the sector index as a direct sum. The same channel sends the product of marginals to the diagonal with weights just specified. Thus the relative entropy to this diagonal is at most the original mutual information. No claim is made that this analytical compression is a local laboratory operation.

Apply the exponential test of section 3 after compression with $u=0$, pairing the matched states with coefficient $t>0$. For $L=\log(A/B)/2$, the following stronger scalar inequality holds:
$$
 \cosh\sqrt{t^2+L^2}
 \le \cosh t+\frac{\sinh t}{t}(\cosh L-1). \tag{6}
$$
Compare coefficients of $t^{2m}L^{2n}$ for $n\ge1$. The coefficient on the left is $\binom{m+n}{n}/(2m+2n)!$ and that on the right is $1/((2m+1)!(2n)!)$. The ratio is one for $n=1$ and on increasing $n$ is multiplied by $(2n+1)/(2m+2n+1)\le1$. This also shows that the first missing power of $L$ is at least four. Zero diagonal weights can be handled on the occupied support.

After multiplication by $2\sqrt{AB}$, (6) bounds the trace in each block by
$$
 (A+B)\cosh t-\kappa(t)(\sqrt A-\sqrt B)^2,\qquad
 \kappa(t)=\cosh t-\sinh(t)/t.
$$
Unmatched states with weight $A$ obey the same inequality with $B=0$ since $\sinh(t)/t\ge1$. As a result
$$
 Z\le\cosh t-\kappa(t)
 \left(1-2\sqrt{q(1-q)}\sum_{\text{chain edges}}\sqrt{p_jp_{j+1}}\right)
 \le\cosh t-\kappa(t)(1-B_N).
$$
For the last step, the tridiagonal matrix with entries $1/2$ between neighbors on a path of length $m$ in vertices has largest eigenvalue $\cos(\pi/(m+1))$. Substitute the sine eigenvectors, one for each mode $1,\ldots,m$. Each chain has at most $N$ vertices. Evaluating $t v-\log Z$ at $t_*$ gives the rigorous finite bound
$$
 I_N(v)\ge f(v)-\log\left[1-(1-v/t_*)(1-B_N)\right]. \tag{7}
$$

### 5b. A matching source

Use the two-register geometry of section 4 with the product diagonal $\tau_N$ given by $q=1/2$ and $p_j=x_j^2$. Instead of the phase-averaged product, take the stationary state
$$
 \sigma_N(t)=\exp(\log\tau_N+tD_N)/Z_N(t),\qquad
 Z_N(t)=\operatorname{Tr}\exp(\log\tau_N+tD_N).
$$
The state is diagonal by total energy, with real positive exchanges. Choose $t_N$ so that the sum of the pair coherences is $v/2$. Equivalently $t_N$ maximizes $tv-\log Z_N(t)$ for $t\ge0$ since $\partial_t\log Z_N=\operatorname{Tr}\sigma_N D_N$. This derivative is zero at zero and approaches one at infinity. The product used as a reference need not be the actual product of marginals. Relative entropy to it is the mutual information plus the two nonnegative marginal relative entropies. Therefore
$$
 I_N(v)\le I_{\sigma_N(t_N)}(X:Y)\le t_N v-\log Z_N(t_N). \tag{8}
$$

For bounded $t\ge0$, uniformly,
$$
 Z_N(t)=\cosh t-\kappa(t)(1-B_N)+O(N^{-3}).
$$
Indeed the endpoints have total weight $O(N^{-3})$. In consecutive sine terms, $L_j=\log(x_j/x_{j+1})$ is bounded and is $O(1/r)$ where $r=\min(j,N-j)$. This follows from the ratio of successive sines or the mean value theorem. Also $x_jx_{j+1}=O(r^2/N^3)$. The difference in (6) is $O(L_j^4)$ uniformly on bounded arguments by the series proof. The sum of errors is $O(N^{-3}\sum r^{-2})$.

Choose a fixed interval $[0,T]$ with $T>t_*$. On this interval the objective converges uniformly to $t v-\log\cosh t$, whose maximum is interior and strictly above its value at $T$. Concavity of the finite objective keeps its maximizer inside the interval for all large $N$. This concavity also follows from the variational formula for log trace exponential. The limiting objective has a strictly negative second derivative bounded away from zero there. The perturbation at first order in $1-B_N$ is the smooth function $1-\tanh(t)/t$, continuously extended at zero. Maximizing a linear bound on its variation against the negative quadratic of the limiting objective adds only $O((1-B_N)^2)$. Hence (8) matches (7) through the term displayed in (5).


### 5c. An explicit separable realization with the same leading correction

The simple twirl in section 4 need not optimize the correction. The following variant attains (5) while remaining separable across $X:Y$.

Choose a fixed integer $m\ge2$ with $m v/(m-1)<1$ and take a sufficiently large fixed $R>2m$. Use the state in section 5b with target contrast $v+C_R/N^3$, for a suitable constant $C_R$. The maximizer still tends to $t_*$ and (8) has the same expansion through $N^{-2}$, since the extra term in the objective is bounded by $T C_R/N^3$. Set just the first and last $R$ exchange entries to zero, keeping all the diagonal probabilities. This is local dephasing on $X$ between the corresponding isolated labels and the central interval. It cannot raise mutual information. The lost contrast is bounded by a constant times $N^{-3}$ since the finitely many omitted pairs have this total weight for $t\in[0,T]$. Choose $C_R$ to dominate that uniform bound. A further mixture with complete label dephasing reduces the contrast to exactly $v$ without increasing the information.

Write $K_j\ge0$ for the exchange entries after these operations. Denote the unchanged diagonal probabilities by $a_{i,0},a_{i,1}$. For every interval $J$ of $m$ consecutive labels put
$$
 b_J=\frac1{m-1}\max_{\{j,j+1\}\subset J} K_j .
$$
Allocate $b_J$ to each of the $2m$ diagonal positions over this interval. Simultaneously allocate $K_j/(m-1)$ to each internal exchange. This entire unnormalized allocation is separable. When $b_J>0$, begin with a uniform label superposition on $J$ times the equal superposition on $Y$. Give successive label amplitudes independent relative signs with means $K_j/((m-1)b_J)\in[0,1]$. Average the product over these choices and over common energy rotations, then multiply the density by $2m b_J$. This gives exactly the indicated entries. Each nonzero edge belongs to $m-1$ intervals, so all exchanges are filled once.

To see that the diagonals suffice, set $Z$ to the normalizer in section 5b. On an active edge $K_j$ is at most
$$
 \frac{x_j x_{j+1}}{2 Z}\,t_N
 \frac{\sinh \sqrt{t_N^2+L_j^2}}{\sqrt{t_N^2+L_j^2}} .
$$
Within $m$ steps of any active edge the successive ratios of $x_i$ are $1+O_m(1/R)$. In this region both diagonal entries at $i$ are $x_i^2(\cosh t_*+O_m(1/R)+o_N(1))/(2Z)$. This follows by taking the diagonals of the same two-by-two exponential, using $|L_j|=O(1/R)$. Hence $K_j/a_{i,y}\le v+O_m(1/R)+o_N(1)$ for each relevant $i,y$. There are at most $m$ intervals containing a given $i$. For sufficiently large fixed $R$ and then sufficiently large $N$, the total allocation at each diagonal position is at most
$$
 \frac{m}{m-1}(v+O_m(1/R)+o_N(1))\,a_{i,y}<a_{i,y}.
$$
The remaining diagonal is nonnegative and separable. This completes the matching upper bound.

## 6. A perfectly readable sign

For $v=1$ the finite formula is particularly simple. For $N\ge2$,
$$
 I_N(1)=\log 2-\log B_N. \tag{9}
$$
In the bound $t-\log Z$ above, divide $Z$ by $e^t$ and let $t\to\infty$. The upper bound on $Z/e^t$ tends to $B_N/2$. This proves necessity. With the sine amplitudes of section 4, give the pair $j$ probability $p_j=x_jx_{j+1}/B_N$ and use the pure equal plus state in each pair. The two signs are perfectly distinguishable. The controlled marginal has weights $q_j=(p_{j-1}+p_j)/2=x_j^2$, with endpoint padding by zero. The outside qubit is uniform. The joint entropy is $H(p)$ and
$$
 H(q)-H(p)=\sum_j p_j\log\frac{p_j}{\sqrt{q_jq_{j+1}}}=-\log B_N .
$$
The same device with normalized two-by-two blocks $\tfrac12\bigl(\begin{smallmatrix}1&v\\v&1\end{smallmatrix}\bigr)$ costs $f(v)-\log B_N$ for every $v$. It has a use in [the many-trial problem](BATCH.md).

There is a useful classical reformulation. Among laws of $J$ on $\{1,\ldots,N-1\}$ the minimum of $H(J+C)-H(J)$ for an independent fair bit $C$ is exactly $-\log B_N$. For any $p$, the output law $q$ above gives the same sum of logarithms. Jensen bounds this below by $-\log\sum\sqrt{q_j q_{j+1}}$ (sum over path edges, adding unused edges can only weaken the bound). The path eigenvalue estimate proves the claim with equality at the displayed $p$. Equivalently this minimizes the Jensen–Shannon divergence of a finite law and its unit translate.

**This classical optimization is already implicit in maximum-entropy random walks.** Take an edge $J$ of an $N$-vertex path with law $p$, orient it by an independent fair bit and call the resulting start and end vertices $V,W$. Both have law $q$. The stationary Markov walk with this one-step law has entropy rate $H(W|V)=H(p)+\log 2-H(q)$. Its greatest possible entropy rate is the log of the largest adjacency eigenvalue, $\log(2 B_N)$, attained at the positive sine mode. This is exactly the same optimization. See [Burda et al., equations (7), (9) and (13)](https://arxiv.org/pdf/0810.4113#page=2) and the earlier work on intrinsic Markov chains. Thus the classical formula and the sine distribution should **not** carry an independent priority claim. The further step here is to bound arbitrary quantum inputs, including mixed states with degenerate controlled energies, and to match this bound with an energy-conserving experiment.

## 7. Comparison with prior results

* [Hall, sections II–III](https://arxiv.org/pdf/1307.2697#page=3) derives sharp mutual-information bounds at given correlation distance in the binary classical and specified two-qubit cases. Here only a particular exchange contrast is fixed. The departures of the diagonal probabilities from a product also cost information. The optimum can pay more in trace distance to pay less in mutual information.
* [Martinelli and Soares-Pinto](https://arxiv.org/pdf/1808.04209#page=4) relate reference-frame sharing to mutual information. [Carmo and Soares-Pinto](https://arxiv.org/abs/2007.15592) analyze shared asymmetry and its relation to entanglement within sectors. [De la Hamette et al.](https://arxiv.org/abs/2112.00046) relate the conditional asymmetry and Rényi-2 entanglement of pure invariant states. These are direct precursors. A binary orbit of a mixed state plus a fixed reader and a restriction on which memory is controlled lead to distinct optimization problems.
* [Šupić, Bancal and Brunner](https://arxiv.org/abs/2007.12950) study partially independent sources in network nonlocality. [Hall and Branciard](https://arxiv.org/abs/2007.11903) quantify dependence between a hidden variable and the settings. Here the settings remain private and independent throughout. The quantity priced is the correlation **between the controlled degrees of freedom and the unturned input to the machine**.
* The use of reference phases and sine weights is established. See [Berry and Wiseman, p. 2](https://arxiv.org/pdf/quant-ph/0009117#page=2). Identity (2), relative entropy to a product, [data processing](https://arxiv.org/abs/2208.12194) and the [Gibbs variational bound](https://arxiv.org/pdf/1512.02615#page=7) are standard tools. The proposed results are the two cost curves, the comparison across the same physical answer table, the finite-size coefficient and its separable realization. They need external priority review.

## 8. Numerical audit

[Independent calculations](verification/bypass.py) check the physical four-qubit probabilities, the two analytical direct constructions, 3,500 random cases of the entropy bounds and the finite ladder. At $v=1/2$ the following values are in bits. The tilted state uses the construction of section 5b. The last column uses the simpler separable state of section 4.

| $N$ | Bound (7) | Tilted state | Twirled product |
|---:|---:|---:|---:|
| 2 | 0.254969 | 0.377444 | 0.500000 |
| 4 | 0.213668 | 0.229185 | 0.234583 |
| 16 | 0.190929 | 0.191214 | 0.191474 |
| 128 | 0.188760 | 0.188761 | 0.188761 |

At $N=8192$ the scaled excess $(N+1)^2(I-f(v))$ in nats is $0.443061$, compared with $0.442952$ predicted by (5). The script separately checks diagonal coverage and the required exchanges in section 5c for $v=0.25,0.5,0.8$. These computations are checks of the formulas. They are not experimental observations or proofs of the general inequalities.

