# What unordered quantum snapshots can tell us

**A path can be real in the data while its interpretation as time remains optional.** In one family of clocks, an observer with exact overlap data can reconstruct the list of snapshots up to reversal using two fewer distinct dates than the direction test requires in its unknown-basis setting. This conclusion needs a promise of consecutive applications of one rule. With arbitrarily long unknown gaps, even a known finite-dimensional unitary can reproduce every ordering to any positive tolerance. Even without a sampling promise, a geometric test can certify that the rays lie along one interval. A stationary quantum model can reproduce every finite pure-state snapshot table.

These are mathematical deductions for review. No claim of priority or empirical confirmation is intended. The clock family comes from [the direction manuscript, §4 and Eq. (8)](../../../studies/direction-window/direction-window.tex). The order, robustness and resource questions here differ from its sign experiment.

## 1. First remove the clock assumption

Suppose we receive a collection of pure states with arbitrary names, one name per port. We can compare ports. Nobody supplies dates, a direction, an origin, a clock generator or a distinguished state. For distinct ports put

$$
s_{ij}=|\langle\psi_i|\psi_j\rangle|^2.
$$

Connect two ports when their score exceeds a specified threshold. If this graph consists of a single path on an even number of vertices and one isolated vertex, the path has precisely two traversals, related by reversal. This is an intrinsic structure. No time law is required to find it. **The traversal is generally not the chronological list.** Converting it into successive ticks requires an additional law, made explicit in §3.

### An interval recovered without dates, a generator or equal steps

There is a stronger positive test than finding a path. Given any finite set of at least two pure rays, use the angle $D_{ij}=\arccos\sqrt{s_{ij}}$ in radians. Compute the following for **every** possible anchor $u$. A successful anchor is an output of the test.

$$
a_i=D_{ui},\qquad g=\min_{i\ne j}|a_i-a_j|,\qquad
\delta=\max_{ij}\left|D_{ij}-|a_i-a_j|\right|.
$$

**Interval certificate.** If $\delta\le e<g/2$, sorting the $a_i$ gives the unique order up to reflection among all real coordinates $y_i$ with $|D_{ij}-|y_i-y_j||\le e$. The radii themselves give one such fit.

*Proof.* Translate a competing fit so $y_u=0$. Then $||y_i|-a_i|\le e$. If two nonanchor points fall on opposite sides, their separation is at least $a_i+a_j-2e$ and at most $|a_i-a_j|+\delta+e$. Hence $2\min(a_i,a_j)\le\delta+3e\le4e$, impossible because each radius exceeds $2e$. On the same side, perturbations of size $e$ cannot reverse the sorted radii.

*Sharp boundary.* In units of $\pi/12$, the three distances $D_{01}=2$, $D_{02}=4$, $D_{12}=3$ give $g=2$, $\delta=1$ at anchor zero. The coordinates $(0,2,4)$ and $(0,-1,3)$ both fit to error one, with different middle points. These are genuine ray distances. In a real three-dimensional space use $e_0$ and two unit vectors at angles $\pi/6,\pi/3$ from it. Rotating the last vector around $e_0$ varies their mutual angle continuously from $\pi/6$ to $\pi/2$, including $\pi/4$.

**Quantum content of the fit.** Suppose the actual ray angles are given and $L=\max_i a_i$ lies strictly between zero and $\pi/2$. After choosing phases, every state is within vector norm $\sqrt{\delta}/\cos L$ of a single two-level rotation

$$
|\phi(a_i)\rangle=\cos a_i\,|u\rangle+\sin a_i\,|w\rangle.
$$

In particular $\delta=0$ gives an exact orbit with possibly unequal spacings. Choose the farthest ray $v=\cos L\,u+\sin L\,w$. Write $\psi_i=\cos a_i\,u+\sin a_i\,w_i$, with $w,w_i$ unit and perpendicular to $u$. At the anchor the bound is immediate. Else put $A=\cos L\cos a_i$, $B=\sin L\sin a_i$, $c=\langle w|w_i\rangle$. Since the absolute derivative of $\cos^2$ is at most one,

$$
\delta\ge \cos^2(L-a_i)-\cos^2 D_{vi}
=(A+B)^2-|A+Bc|^2
\ge 2AB(1-\operatorname{Re}c).
$$

Thus $\|\psi_i-\phi(a_i)\|^2=2\sin^2 a_i(1-\operatorname{Re}c)\le\delta\tan a_i/(\sin L\cos L)\le\delta/\cos^2 L$.

The order proof uses any table of distances. The vector estimate uses the actual ray angles, so measurement uncertainty must enter a separate error budget. This is a criterion for a selected class of interval geometries. It derives neither a time unit nor a direction. Section 5 shows why even an exact arc need not identify a sampling chronology.

### A static alternative

Here is a countermodel for any finite list of normalized snapshots, including such a path. Build

$$
|\Omega\rangle=N^{-1/2}\sum_i |i\rangle|\psi_i\rangle
=\sum_j \sqrt{\lambda_j}|u_j\rangle |v_j\rangle
$$

using a Schmidt decomposition on the right. Assign arbitrarily chosen distinct energies $e_j$ to $u_j$ and complementary energies $E-e_j$ to $v_j$. Complete the two local Hamiltonians arbitrarily on unused directions. Their sum has $|\Omega\rangle$ as an eigenvector of energy $E$. Conditioning on the label $i$ gives $|\psi_i\rangle$ with probability $1/N$ regardless of these choices. Even demanding a conserved **joint** readout leaves the one-shot table unchanged. Replace each joint measurement effect $F$ by $\sum_\lambda P_\lambda F P_\lambda$, where the $P_\lambda$ project onto the total energy eigenspaces. The new effects are positive, still sum to identity, commute with total energy and have the same probabilities on $|\Omega\rangle$.

This construction allows freely chosen energies and global measurements. It does not preserve a prescribed local measurement apparatus or its effects on other inputs. It rules out identifying a physical generator, a measurement history or a cause of time from these tables and stationarity alone. Independent controls and restrictions on the apparatus can supply additional evidence.

## 2. How much order does one repeated step buy?

**Diagnostic assumption.** The ports are independent preparations of the rays in one consecutive block $|\psi_j\rangle=U^j|\psi_0\rangle$, shuffled by an unknown permutation. A common basis change is irrelevant. Assume the source uses a maximum-delay clock of dimension $d\ge3$ from the direction manuscript. A rival explanation can use **any** fixed unitary, with no spectrum, phase or dimension restriction. Every such explanation gives a constant score at each absolute separation. We only use this necessary condition.

Put $t=d-1$, $m=d-2$ and $N=2m+1=2d-3$. The manuscript's Eq. (8) gives, for $x=|\langle\psi_0|U^t|\psi_0\rangle|^2\in(0,1)$,

$$
s(h)=
\begin{cases}
0 &1\le h<t,\\
x &h=t,\\
(1-x)^2x^{j-1} &h=t+j,\quad 1\le j<t.
\end{cases}
$$

Only lags through $2m$ are used. For an explicit family valid in every dimension, take $a=3/5$, $b=4/5$, $z=(3+4i)/5$ in the manuscript's normal form. Its phase test is nonzero because $(3+4i)^k$ is congruent to $3+4i$ modulo 5 for every positive $k$. Thus $z^t$ is never real.

**Minimum nontrivial length.** At $N=2d-3$, knowing which overlaps vanish determines the order up to reversal. At every length $3\le n<N$, even the full complex Gram matrix of pairwise inner products permits another ordering. Lengths one and two have only one class modulo reversal. This is a first sufficient length, with no monotonicity claim about arbitrarily longer unlabelled blocks.

*Proof of uniqueness.* Connect two different vertices if their score is nonzero. The true graph has an edge exactly for $|i-j|>m$. It has one isolate, the middle. In any rival equal-lag representation, let $h$ be the smallest active lag. With vertices numbered $0,\ldots,N-1$, a vertex has a neighbor exactly when a step $h$ to its left or right stays in the block. Thus there are $\max(0,2h-N)$ isolates, forcing $h=m+1$. Every larger lag must be active, since otherwise the graph has fewer edges than the original. The nonisolated vertices split into left $0,\ldots,m-1$ and right $m+1,\ldots,2m$. Each extreme connects to the entire opposite side, making the graph connected away from the isolate. The two sides are therefore determined up to exchange. Degrees on each side are exactly $1,\ldots,m$, each once. They determine every position, and exchanging sides reverses the list.

*Proof of failure on shorter blocks.* Put $a_0=\max(0,n-t)$. The adjacent positions $a_0,a_0+1$ are each at distance at most $m$ from every other position. Their two rays are orthogonal to each other and to all others. Swapping them preserves the complex Gram matrix and is neither identity nor reversal. A unitary exchanging those two vectors and fixing their orthogonal complement conjugates the original step to a step realizing the swapped list. This works even if the spectrum is known, provided the step and starting ray need only match up to a common unitary change of basis.

## 3. A robust decoder using only two lags

For $m\ge1$ put $H=\min(x,(1-x)^2)$ and $L=x(1-x)^2$. Then $H>L$. True edges of lags $m+1,m+2$ have scores at least $H$. Every other off-diagonal score is at most $L$. At $m=1$ only lag $m+1$ fits, and the same bounds work.

Thresholding at $(H+L)/2$ recovers this graph even with worst-case score error strictly below $\gamma=(H-L)/2$. For $x=1/2$, $\gamma=1/16$. The dimension-independent bound is largest at $x=(3-\sqrt5)/2$, giving $\gamma=(\sqrt5-2)/2\approx0.118$. Indeed $H-L$ increases as $x^2(2-x)$ up to this crossing and decreases as $(1-x)^3$ afterwards. This optimization concerns this uniform two-band bound only.

**Decoder.** Write $L_i=i$, $R_i=i+m+1$, $0\le i<m$. There is one isolate at $m$. The edges $L_i R_i$ and $L_i R_{i+1}$, when present, form the single path

$$
L_{m-1},R_{m-1},L_{m-2},R_{m-2},\ldots,L_0,R_0.
$$

Start at either endpoint. Assign alternating vertices to the left and right halves, both in descending index order, and put the isolate in the middle. The two starts yield reversals. Use a final comparison with the expected graph to reject malformed inputs.

**Why no other equal-step explanation works.** The isolate forces the smallest active lag to be $m+1$ as before. At position zero the degree equals the number of active lags, hence at most two. Lag $m+1$ accounts for $m$ edges. The path has $2m-1$ edges, so if $m>1$ the remaining $m-1$ edges must come from lag $m+2$. The decoder now applies. The argument allows any competing set of lag values.

If a second model merely fits a noisy table, let $H'$ and $L'$ be the graph's observed lower edge score and upper nonedge score. Any equal-lag fit with entrywise error $e$ satisfying $2e<H'-L'$ has the same order up to reversal. An equal-lag prediction cannot cover both an edge and a nonedge. In particular an observation error $\epsilon$ and fit error $e$ are safe when $\epsilon+e<\gamma$. Decoding the planted order alone only requires $\epsilon<\gamma$.

## 4. Copies needed for an operational measurement

**Claim under a specified resource model.** Supply $r$ identical independent copies at each port, with a common unknown basis. Allow arbitrary joint quantum measurements. For any fixed known $x\in(0,1)$ and fixed target worst-case success strictly between zero and one, the asymptotic minimum $r$ for exact ordering modulo reversal at $N=2d-3$ is $\Theta(\log d)$. There are $Nr$ individual preparations. The bound leaves gate count unconstrained. The upper bound uses coherent access to all ports. The schedule for the reader below is supplied. It cannot establish the emergence of measurement operations.

**Upper bound.** On one pair of ports the swap observable has outcomes $\pm1$ and expectation $s_{ij}$. Average the $r$ commuting swaps between corresponding copies of that pair. Use a two-outcome projection testing only whether this average exceeds $(H+L)/2$. Do **not** resolve the individual outcomes. On the original product state the wrong side of the threshold has probability at most $\exp(-r\gamma^2/2)$ by [Hoeffding's bounded-variable inequality](https://doi.org/10.1080/01621459.1963.10500830).

Apply these binary projectors sequentially on the same registers for all $M=N(N-1)/2$ pairs. They need not commute with one another. [Gao's quantum union bound, Theorem 1(b)](https://arxiv.org/abs/1410.5688) bounds overall failure by $4M\exp(-r\gamma^2/2)$. Thus

$$
 r\ge \frac{2}{\gamma^2}\log\frac{4M}{\eta}
$$

suffices for success at least $1-\eta$. Each swap commutes with every common basis change and the sum of identical one-port energies, as do the spectral projections and the resulting joint measurement effects. This does not guarantee a local implementation.

For a direct check of the union bound, let $P_i$ be the correct projector for test $i$, $v_0$ the unit input and $v_i=P_i v_{i-1}$. The total loss $D=1-\|v_M\|^2=\sum_i\|v_{i-1}-v_i\|^2$ obeys

$$
D\le 2\operatorname{Re}\langle v_0,v_0-v_M\rangle
=2\sum_i\operatorname{Re}\langle (I-P_i)v_0,v_{i-1}-v_i\rangle
\le 2\sqrt{D\sum_i\|(I-P_i)v_0\|^2}.
$$

The middle equality holds because each increment is orthogonal to the range of its projector.

**Lower bound.** For $m\ge2$, restrict the adversary to independently exchanging the states at the $m$ disjoint pairs $(i,i+m+1)$, with fair bits. These $2^m$ possibilities are distinct even modulo reversal, since reversal exchanges the first pair with the last while each allowed swap preserves every pair as a set. Give the reader the ordered templates and the common basis for free, keeping the swap bits secret. For one pair the two alternatives have vector overlap $x^r$. With rank-one density matrices $A,B$ their optimum binary success is

$$
p=\frac{1+\sqrt{1-x^{2r}}}{2}.
$$

Indeed $A-B$ has nonzero eigenvalues $\pm\sqrt{1-x^{2r}}$ for $r\ge1$, from its trace and trace of its square. Guessing by the sign of $A-B$ attains this value. The positive matrix $Y=(A+B+|A-B|)/4$ dominates both $A/2$ and $B/2$, and has trace $p$. Tensor these bounds across pairs. The product dominates each prior-weighted joint alternative. Summing traces against the measurement effects proves success at most $p^m$ even for joint measurements. The common remaining port carries no information. Independent binary tests attain this bound for this easier task.

Consequently worst-case success $s>0$ requires

$$
s\le p^m\le \exp(-m x^{2r}/4),
\qquad
r\ge \frac{\log(m/(4\log(1/s)))}{2\log(1/x)}.
$$

Together these bounds give the claimed scaling. There is no comparable uniform guarantee over all maximum-delay clocks as $x\to1$. For fixed $r$ the bound $p^m$ tends to $2^{-m}$.

## 5. Drop the equal-spacing promise

**Arbitrary order at any nonzero tolerance.** Fix the actual finite-dimensional unitary $U$ and initial state. No alternative dynamics are needed. Cover its normalized vector orbit by finitely many cells of diameter below $\epsilon$, assigning one cell to each point. Write $K$ for the number of cells. For any required lower bound $M$, two of the $K+1$ indices $j(M+1)$, $0\le j\le K$, have the same color. Their positive difference $q$ obeys $M<q\le K(M+1)$. Unitarity gives

$$
\|U^{x+q}\psi-U^x\psi\|<\epsilon
$$

for every starting index $x$. For any requested ordering of snapshots, choose each next near-return with $M$ equal to the previously chosen index. This gives increasing indices matching the requested list to the required accuracy. The argument is a direct application of [finite-dimensional recurrence, Wallace, Theorem 6](https://arxiv.org/pdf/1306.3925).

For finitely many copies, choosing $\epsilon$ arbitrarily small also makes every joint measurement arbitrarily uninformative about which ordering was used. The norm difference of two normalized product vectors is bounded by the sum of individual differences by telescoping. Their trace distance is no larger. Fix a reference array of named ports. For each possible chronological order, pick an increasing schedule approximating that array in the requested order, then place the preparations back in their named ports. On the common reference array the output probabilities for all order classes sum to one. At least one class has probability at most $2/N!$ for $N\ge2$ when reversals are identified. The actual array for that class can be made arbitrarily close to the reference. Thus no fixed finite-copy procedure can guarantee success above the random-order baseline uniformly over unrestricted gaps. This approximation argument concerns passive samples. Exact equality can fail for a nonperiodic orbit. The argument does not cover a bounded horizon, guaranteed sampling density, records of internal interventions or an externally supplied schedule.

## 6. What was checked

[Chronology.lean](Chronology.lean) imports only Lean's standard distribution. Its seven final axiom reports contain only built-in logical principles.

| Result | Formal scope |
|---|---|
| `lineOrder` | An anchor and sufficiently separated radii force the order of all line fits within tolerance on an integer grid. |
| `reconstruction` | Full support graph at $2m+1$ forces identity or reversal among all permutations preserving constant lag classes. |
| `ambiguity` | For every shorter nontrivial block, a nonidentity, nonreversal shuffle preserves every entry of an abstract Gram table with the stated zeros. |
| `twoBandReconstruction` | The two-lag graph alone suffices. The proof forces the two end vertices and follows the path. |
| `robustBands` | Every equal-lag fit inside the stated separation bound has the same order modulo reversal, for scores scaled to integers. |
| `recurrence`, `anyOrder` | A finite cover and translation of near-returns imply bounded individual return indices and arbitrarily reordered increasing samples. |

The quantum realizations, finite cover from compactness, real-valued estimates, copies bound and physical interpretation are analytic arguments. They are outside this Lean file. The [exact Python check](check_chronology.py) checks the interval boundary, constructs the unitary directly using Gaussian integers, checks the Gram swaps, tests the noisy path decoder and exhaustively checks both graphs through $d=6$. It also realizes all 120 orders of five snapshots on one nonperiodic two-level orbit.

Run from this directory with Lean 4.24.0 and Python 3.10 or later. No external packages are needed.

```sh
lean Chronology.lean
python3 check_chronology.py
```

The conclusion for the research question is narrow. A measurement can expose a rigid relation among preparations. The consecutive-step promise supplies the reason to treat that relation as chronology. Recovering the same structure under freely chosen interventions, without assigning dates to the interventions, would be stronger evidence.
