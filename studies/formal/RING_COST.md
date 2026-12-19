# How many Bell pairs does a clock ring need?

A derivation for the [offline reader](../../explainer/index.html#cost). The [eight-page companion](../relational-time/Ring_Cost.pdf) records the earlier argument and its original review status. The proof below follows the current Lean development. Open any named result in the reader to inspect its full statement, hypotheses and dependencies. Each section also links to its local source files.

## 1. The result and its scope

Three, four, five and six stations need exactly one, two, three and four extra Bell pairs, respectively. A protocol with fewer pairs cannot even approach the joint receiver's score, however many rounds of classical communication it uses.

### Which experiment?

Place one balanced, single-excitation probe on each directed edge of a cycle of $N$ stations. Each station applies its own independent uniform phase to its probe excitations. The receiver has a preassigned collection of ideal Bell pairs independent of the phases. Each connects different stations. Parallel pairs count separately. Only the probes acquire the unknown phases.

After encoding, the stations can use local operations and classical communication (LOCC). A report contains one angle per edge. Score an edge by the expected cosine of its angle error over the prior and **all** outcomes. The reports need not sum to zero around the ring. The readout can destroy the input. There is no charge for local processing or classical messages.

Let $M_N$ be the best single-edge score of a joint receiver. [One joint measurement](../../explainer/index.html#proof/RingResult.greatest) reaches it on every edge. Write $R_N^{\mathrm{fin}}$ for the minimum extra pair count for exact finite attainment, and $R_N$ for the corresponding minimum allowing limits of randomized score vectors. The budget holds in each run.

$$
 M_N=\frac12+(\sqrt 2-1)2^{1-N}.
$$

For $N\ge 4$, [RingResult.interval](../../explainer/index.html#proof/RingResult.interval) proves

$$
 \left\lceil\frac N2\right\rceil \le R_N \le R_N^{\mathrm{fin}} \le N-2.
$$

| Stations | Paper II | Both costs now | Joint score |
|---------:|:---------|:----------------|------------:|
| 3 | 1 | **1** | 0.603553 |
| 4 | 1–2 | **2** | 0.551777 |
| 5 | 2–3 | **3** | 0.525888 |
| 6 | 2–4 | **4** | 0.512944 |
| 7 | 3–5 | 4–5 | 0.506472 |
| 8 | 3–6 | 4–6 | 0.503236 |

Scores are rounded. [The four exact cases](../../explainer/index.html#proof/RingResult.through_six) cover both costs. The first unresolved case here is seven stations, at four or five pairs.

### What changed?

The [companion](../../explainer/index.html#page/cost/1) proposed the higher lower bound. The formal proof starts from the physical state, rederives the connected-cover obstruction, and obtains a **strict loss uniform over every protocol below the threshold** for a fixed ring. It replaces an argument about the support of a limiting distribution with an inequality on single measurement rows and a forbidden transition between successive local operations. At four and five the general lower bound meets the construction. At six a [separate proof](../../explainer/index.html#ring/15) rules out all three-pair layouts. It keeps the complete measurement through a second limit.

The result is machine checked for the definitions here. The model and its interpretation still merit independent review. There is no claim of publication priority, a numerical lower bound on the loss, or an exact minimum for $N\ge 7$.

### How to audit the theorem

Start with [the physical gap](../../explainer/index.html#proof/RingResult.physical_gap). Its hypotheses mention the actual input and measurements. There is no assumption about rank, a dark outcome, or a limiting distribution. Compare [finite attainment](../../explainer/index.html#proof/RingResult.finite_iff) with [the limiting criterion](../../explainer/index.html#proof/RingResult.operational_iff). Both ask for the greatest vector under componentwise comparison against all joint receivers.

### Four ways through the proof

- For the physical reduction, follow the [input and score](../../explainer/index.html#ring/2), [local operations](../../explainer/index.html#ring/3), and [general outcomes](../../explainer/index.html#ring/4).
- For the obstruction, start with the [reference experiment](../../explainer/index.html#ring/5) and follow it to the [forbidden transition](../../explainer/index.html#ring/10). The [triangle](../../explainer/index.html#ring/11) uses a separate argument.
- For the endpoints of the interval, inspect the [achieving receiver](../../explainer/index.html#ring/12), [passage to limits](../../explainer/index.html#ring/13) and [reports on infinite records](../../explainer/index.html#ring/14).
- For six stations, start with [the seventy-four classes of layouts](../../explainer/index.html#ring/15), then see [the two limits](../../explainer/index.html#ring/16) and [where completeness is used](../../explainer/index.html#ring/21).

**Files** [RingResult](RingResult.lean)

## 2. From excitations to the joint score

Each probe carries a single excitation shared between its ends. A binary word records the location of every excitation. All the phase information is visible in those words, with one important degeneracy.

### The physical basis

Write $i^+$ and $i^-$ for the successor and predecessor of station $i$. Set $z_i=e^{-\mathrm i\alpha_i}$, where $\alpha_i$ is the phase at that station. Edge $i$ joins $i$ to $i^+$. Set $s_i=1$ when its excitation sits at $i$, and $s_i=0$ when it sits at $i^+$. The local registers store $(s_i,s_{i^-})$ after a fixed bit relabeling on the second register. The excitation count is $1+s_i-s_{i^-}$.

Before relabeling, write $a_i,b_i$ for the two physical sensor bits at station $i$. The [occupation-basis calculation](../../explainer/index.html#proof/RingPairs.expand) uses the amplitudes

$$
 \begin{aligned}
 P(a_i,b_{i^+})&=\frac{\mathbf 1_{a_i+b_{i^+}=1}}{\sqrt2},\\
 B(u,v)&=\frac{\mathbf 1_{u=v}}{\sqrt2}.
 \end{aligned}
$$

Multiply one $P$ per sensing edge, one $B$ per extra pair, the indicators fixing unused slots to zero, and the phase $z_i^{a_i+b_i}$ for each station. Reversing the label of $b_i$ makes the two ends of an encoded edge agree. [This local permutation preserves every adaptive score](../../explainer/index.html#proof/RingPairs.equivalent). Conjugate each measurement matrix by the permutation and reindex the sum over its outputs.

For $L$ extra Bell pairs, $u\in\{0,1\}^L$ records the common bit at the ends of each pair. Write $e(s,u)$ for the resulting product basis label. The state is

$$
 \begin{aligned}
 \Phi_s(z)&=\prod_i z_i^{1+s_i-s_{i^-}},\\
 |\psi(z)\rangle&= \frac{\sum_{s,u}\Phi_s(z)|e(s,u)\rangle}{\sqrt{2^{N+L}}}.
 \end{aligned}
$$

Every term has the same modulus and a distinct label. The auxiliary bits acquire no phase. [Normalization before relabeling](../../explainer/index.html#proof/RingPairs.normalized) and [the excitation count](../../explainer/index.html#proof/RingPhysical.encode) are checked in the full physical basis. Factoring out $\prod_i z_i$ leaves the character $\chi_s=\prod_{i\in s} z_i/z_{i^+}$, identifying a word with its set of ones.

### The exceptional sector

Let $b_s$ be one receiver row applied to word $s$ with the normalized Bell state inserted. The row's probability is $2^{-N}|\sum_s b_s\chi_s|^2$. The empty and full words both give character one. Their amplitudes add coherently. Use the response

$$
 f_s=\begin{cases}
 (b_\varnothing+b_E)/\sqrt2 & s\in\{\varnothing,E\},\\
 b_s & \text{otherwise}.
 \end{cases}
$$

Here $E$ is the entire set of edges. The antisymmetric combination of the constants is invisible to every signal, yet a complete receiver has to accommodate it.

### A single edge

For a unit report $U_i=e^{\mathrm i\theta_i}$ the [cosine score](../../explainer/index.html#proof/RingCosine.cosine_error) is $\cos(\theta_i-(\alpha_i-\alpha_{i^+}))$. Average its product with the row probability over independent Haar phases. Shifting one station proves that a product of edge characters integrates to zero unless all its edge exponents agree. For the first harmonic, represent the two copies of the merged sector by the full word on the left and the empty word on the right. [Exactly the forward flips survive](../../explainer/index.html#proof/RingFourier.matched).

Writing $s-i=s\setminus\{i\}$, this row contributes

$$
 2^{-N}\sum_{s\ni i} w_{i,s}
 \operatorname{Re}\!\left(f_s\overline{U_i f_{s-i}}\right).
$$

Of the $2^{N-1}$ flips, the two touching the merged sector have weight $\sqrt2$. The others have weight one. [RingCosine.edge_integral](../../explainer/index.html#proof/RingCosine.edge_integral) evaluates the integral, including these exceptional terms.

Summing over a complete measurement gives unit squared norm for each response column. Use $2\operatorname{Re}(a\bar b)=|a|^2+|b|^2-|a-b|^2$. Each flip contributes at most its weight divided by $2^N$. Their sum is $M_N$, and every shortfall is a sum of squared errors. [RingPOVM.matrix_measure](../../explainer/index.html#proof/RingPOVM.matrix_measure) proves this ceiling even for a positive operator-valued measure on the word space with measurable reports.

### Can a joint receiver use more of the physical space?

A general joint measurement acts on all the probe registers and auxiliary pairs. To reduce it to the word space, send each word to its normalized superposition over the extra pair bits,

$$
 V|s\rangle=2^{-L/2}\sum_u|e(s,u)\rangle .
$$

Distinct labels give $V^\dagger V=I$. The [full state](../../explainer/index.html#proof/RingJointInput.vector) is the word state mapped by $V$, up to a common phase. For every physical effect $F$, [the Born probability](../../explainer/index.html#proof/RingJointInput.born) equals the probability for $V^\dagger F V$ on the word state. Compression preserves positivity and completeness. [Integration over each measurable event](../../explainer/index.html#proof/RingJointInput.event) recovers the probability assigned to that event by the original measurement.

This proves [the same upper bound on the full physical space](../../explainer/index.html#proof/RingJointInput.bound), including general outcome spaces and any fixed auxiliary layout. In the original occupation basis, [RingBenchmark.event](../../explainer/index.html#proof/RingBenchmark.event) and [RingBenchmark.bound](../../explainer/index.html#proof/RingBenchmark.bound) give the event identity and ceiling directly for the product of pair amplitudes. [The finite receiver](../../explainer/index.html#ring/12) reaches it simultaneously.

**Files** [RingPairs](RingPairs.lean) · [RingStation](RingStation.lean) · [RingPhysical](RingPhysical.lean) · [RingEncoding](RingEncoding.lean) · [RingHaar](RingHaar.lean) · [RingFourier](RingFourier.lean) · [RingCosine](RingCosine.lean) · [RingScore](RingScore.lean) · [RingCap](RingCap.lean) · [RingJoint](RingJoint.lean) · [RingPOVM](RingPOVM.lean) · [RingJointInput](RingJointInput.lean) · [RingBenchmark](RingBenchmark.lean)

## 3. Why a physical protocol gives local effects

The starting definition acts on the state vector itself. A station transforms its own register. Later stations may choose what to do based on the record so far. The product structure used in the lower bound follows from this evolution.

### Follow a single record

A finite measurement at station $a$ consists of matrices $B_j$ with $\sum_j B_j^\dagger B_j=I$. On branch $j$, apply $B_j$ to the index of $a$, retaining the unnormalized state. A terminal report contributes the squared state norm times its edge cosine, integrated over the prior. A branch sums its children's contributions.

Collect each site's local operators into an ordered product $A_i$. Induction gives the state $(\bigotimes_i A_i)|\psi\rangle$ at the record. Set $M_i=A_i^\dagger A_i$. Summing over **every** output register gives the probability

$$
 \langle\psi|(\bigotimes_i M_i)|\psi\rangle .
$$

Only $M_a$ changes at this step. Its children are positive and satisfy

$$
 M_{a,j}=A_a^\dagger B_j^\dagger B_j A_a,\qquad
 \sum_j M_{a,j}=M_a .
$$

[RingLaboratory.reduction](../../explainer/index.html#proof/RingLaboratory.reduction) and [RingPhysical.terminal](../../explainer/index.html#proof/RingPhysical.terminal) prove these identifications. Refining a final coarse outcome into one row per local output preserves its report and **every edge score** by additivity. The proof uses rank-one effects at the end, with arbitrary positive effects allowed along the way.

### Can the effect tree overstate what is physically possible?

Suppose $M=A^\dagger A$ and positive children $F_j$ sum to $M$. Their supports lie in the support of $M$. Form

$$
 B_j=\sqrt{F_j}\,M^+ A^\dagger,\qquad
 P=A M^+ A^\dagger .
$$

Here $M^+$ is the inverse on the support and zero on the kernel. Then $B_j A=\sqrt{F_j}$ and $\sum_j B_j^\dagger B_j=P$. The extra outcome $I-P$ completes the instrument and annihilates $A$. This handles singular and zero prefixes. [RingRealize.complete](../../explainer/index.html#proof/RingRealize.complete) and [RingDevice.at_root](../../explainer/index.html#proof/RingDevice.at_root) give the converse from the identity. The extra outcome contributes zero.

### Registers, private memory and padding

For a common site dimension the state-vector model reserves slots for every auxiliary bit, setting unused slots to zero. The proof also treats the actual local ports, two probe registers and just the incident Bell halves. Inserting the fixed zeros is an isometry. Compressing tests along it is positive and unital. [RingResult.unpadded](../../explainer/index.html#proof/RingResult.unpadded) proves equality of attainable score vectors.

The more general memory model pulls a future positive test back to the input of an operation. Each record may have its own finite memory spaces. Only the acting site's map changes. Private Kraus labels can be summed out before future decisions. [RingResult.local_maps](../../explainer/index.html#proof/RingResult.local_maps) relates these well-founded trees to the state-vector experiment. The next step explains why their outcomes can range over a continuum.

**Files** [RingLaboratory](RingLaboratory.lean) · [RingDevice](RingDevice.lean) · [RingKraus](RingKraus.lean) · [RingBorn](RingBorn.lean) · [RingInstruments](RingInstruments.lean) · [RingRealize](RingRealize.lean) · [RingImplementation](RingImplementation.lean) · [RingMemory](RingMemory.lean) · [RingPadding](RingPadding.lean) · [RingPorts](RingPorts.lean)

## 4. Continuous outcomes and finite replacement

A branch with one exact real-valued outcome can have probability zero. Instead of conditioning on that singleton, keep the unnormalized local effect and all $N$ continuation scores together and integrate them. This gives an exact reduction for the quantities the experiment scores.

### From a Choi measure to local operations

Start with a countably additive positive matrix measure $Q$ for a finite-dimensional instrument. The matrix is indexed by output and input labels. Its total output partial trace must equal the input identity. Take $\mu(S)=\operatorname{tr}Q(S)$. This finite measure dominates every coordinate because a positive matrix with zero trace vanishes.

1. Apply the Radon–Nikodym theorem to the real and imaginary coordinates. The integral over each measurable event recovers $Q(S)$.
2. Prove positivity almost everywhere. If a point in the support of the density's distribution lay outside the closed positive cone, a small ball around it would avoid that cone. Averaging on its positive-measure preimage gives a positive matrix still inside the ball, a contradiction. Set the exceptional density to zero.
3. Take a measurable positive square root. On the closed cone, squaring is continuous and injective with a measurable inverse on its image. Reshape its rows into Kraus operators $K_j=K_j(w)$, with convention
   $$
   \frac{dQ}{d\mu}(w)_{(o,d),(p,e)}
     =\sum_j\overline{(K_j)_{o,d}}(K_j)_{p,e}.
   $$

The pullback of an output test $V$ is $\sum_j K_j(w)^\dagger V K_j(w)$. [Event recovery](../../explainer/index.html#proof/RingChannel.event) holds on every measurable set. Integrating the pullback of $I$ gives $I$. No station has to disclose the private label $j$. See [positivity](../../explainer/index.html#proof/RingRadon.PositiveMeasure.psd), [measurability](../../explainer/index.html#proof/RingDensity.measurable_root) and [completeness](../../explainer/index.html#proof/RingChannel.complete).

### Why finitely many branches suffice for these scores

Fix all passive effects. In a finite-dimensional real vector space collect the pairs $(F,x)$ for which there is a finite continuation from active effect $F$ with unnormalized edge scores $x$. Splitting the active effect into two alternatives adds pairs. Scaling the active effect and its scores by any nonnegative number gives another feasible pair. This is a convex cone.

**The subtle point is closedness.** An approximation by simple functions alone would only put the integral in the closure. [RingCone.integral](../../explainer/index.html#proof/RingCone.integral) puts it in the cone itself. Restrict to the smallest linear subspace containing almost all values. If the integral were outside the cone, separation from its relative interior would give a nonzero linear functional nonnegative on the cone and nonpositive at the integral. The functional must vanish almost everywhere, contradicting minimality of the subspace.

### Apply the lemma at each record

In a well-founded adaptive tree a child continuation exists on a full-measure set. The local effect density integrates to the parent effect. The continuation scores are assumed almost everywhere strongly measurable. Their absolute values are dominated by integrable linear budgets, using the same bound for a report and its negative. The parent's pair is therefore the integral of feasible pairs. Induction gives a finite realization.

[RingResult.continuous_outcomes](../../explainer/index.html#proof/RingResult.continuous_outcomes) identifies the **score sets**. This replacement can change the outcome distribution, the record tree and the measurement itself. It requires no bound on the number of outcomes in advance. For infinite paths, see [cutoffs](../../explainer/index.html#ring/13) and [reports on the whole record](../../explainer/index.html#ring/14).

**Files** [RingRadon](RingRadon.lean) · [RingDensity](RingDensity.lean) · [RingChoi](RingChoi.lean) · [RingChannel](RingChannel.lean) · [RingCone](RingCone.lean) · [RingScale](RingScale.lean) · [RingContinuum](RingContinuum.lean) · [RingIntegrable](RingIntegrable.lean)

## 5. A reference experiment that sees every input

Some outcomes have zero probability for every encoded signal. They still constrain a complete local measurement. To keep track of them, evaluate the same protocol on the maximally mixed physical input as a mathematical reference.

### Prefix probabilities

Let $D$ be the full padded input dimension and set $r=1/D$. At a prefix with accumulated effects $M_i$ the reference probability is

$$
 \rho=r\prod_i\operatorname{tr} M_i .
$$

A zero factor has zero effect, so discarding that branch changes no score. On a live branch write $F_i=M_i/\operatorname{tr}M_i$ and $F=\bigotimes_i F_i$. Under the reference law, the conditional weight of child $j$ is $\operatorname{tr}M_{a,j}/\operatorname{tr}M_a$. Every passive $F_i$ stays fixed. The weighted average of the new active factor is $F_a$.

Consequently any fixed normalized physical input $\xi$ defines a test $p_\xi=\langle\xi|F|\xi\rangle$ between zero and one. It starts at $r$ and averages back to the parent at every step. This holds even when $\xi$ lies outside the span of the encoded signals. The same averaging rule holds for every separately affine test.

### The price of a bad row

Use the normalized terminal row and the responses from [the edge calculation](../../explainer/index.html#ring/2). Define its energy

$$
 H=\sum_i\sum_{s\ni i} w_{i,s}|f_s-U_i f_{s-i}|^2 .
$$

For actual mean edge score $\bar x$, the reference expectation satisfies

$$
 \mathbb E_{\mathrm{ref}} H=2N\,2^N r\,(M_N-\bar x).
$$

The factor $r$ converts the physical sum to the normalized reference average. A leaf's score density can exceed one. Its reference expectation is the physical score. [The root](../../explainer/index.html#proof/RingObservation.Trial.loss_root) and [the leaves](../../explainer/index.html#proof/RingObservation.Trial.loss_last) are linked by the same affine loss. This avoids treating the fictitious input as the signal ensemble.

### Remove report phases without assuming consistency

Omit one edge $d$. Multiply the word by $\overline{U_i}$ for every included $i\ne d$ and choose the correction on $d$ so that the total correction is one. Both constants keep their original amplitudes. Words missing $d$ connect to the empty word by flips avoiding $d$. The other words connect to the full word the same way.

Every step has error at most $\sqrt H$ since its weight is at least one. The path has at most $N$ steps. If $c=(b_\varnothing+b_E)/\sqrt2$ and $\tilde f_s$ is the corrected response, then

$$
 |\tilde f_s-c|^2\le N^2 H .
$$

[RingForest.calibrated_distance](../../explainer/index.html#proof/RingForest.calibrated_distance) proves this bound with arbitrary reports. These phase factors can be absorbed into local rows without affecting the test weights. For the fourteen nonconstant words selected below the total squared error is at most $14N^2 H$.

**Files** [RingRun](RingRun.lean) · [RingTrace](RingTrace.lean) · [RingReady](RingReady.lean) · [RingJoin](RingJoin.lean) · [RingPlay](RingPlay.lean) · [RingAffine](RingAffine.lean) · [RingIntegral](RingIntegral.lean) · [RingObservation](RingObservation.lean) · [RingForest](RingForest.lean) · [RingGrid](RingGrid.lean)

## 6. Which Bell networks survive the first test?

Draw the sensing edges and the extra Bell links in different colors. The sensing edges set the estimation problem. The Bell links determine which stations can share quantum resources. Below $\lceil N/2\rceil$ pairs, there are only two local patterns left to exclude for $N\ge4$.

### A component must touch every sensing edge

Suppose no connected component of the Bell graph covers the sensing cycle. Pick an edge $i$. The components of its two ends each miss a sensing edge, say $j$ and $k$. All other components miss $i$. This assigns each station an invisible bit among three choices, with the same choice at both ends of every Bell link. Choices can repeat.

For a corrected terminal row, the product of the four amplitudes for even subsets of these choices equals the product for odd subsets. With subscripts denoting sets this reads

$$
 b_\varnothing b_{ij} b_{ik} b_{jk}=b_i b_j b_k b_{ijk}.
$$

The same holds on taking complements. To see why, expand the four amplitudes into four sums over Bell bits. At each station toggle its invisible choice to pair the four even configurations with the odd ones. The local row sees the same inputs. Since the two ends of every link use the same permutation of copies, the Bell assignments are only reindexed. [RingCube.cube](../../explainer/index.html#proof/RingCube.cube) checks the identity even when two choices coincide.

At zero energy all nonempty selected sets are proper because $N\ge4$. Their amplitudes are $c$. If $c\ne0$, cancellation gives $b_\varnothing=c$ and the complement identity gives $b_E=c$. But $b_\varnothing+b_E=\sqrt2 c$. Thus $c=0$.

Bounded corrected amplitude arrays satisfying the parity identities form a compact set. The [penalty argument](../../explainer/index.html#ring/9) gives $|c|^2\le\varepsilon+C H$ for any fixed $\varepsilon>0$. The central-sector test averages to $r$ at the root. Taking $\varepsilon<r$ forces positive mean energy. [RingUncovered.uncovered_gap](../../explainer/index.html#proof/RingUncovered.uncovered_gap) proves this part independently of Paper II.

### Count a connected cover

Write $m=\lceil N/2\rceil$. A cover needs at least $m$ stations, since each touches two sensing edges. Connecting $v$ stations needs at least $v-1$ Bell links. With fewer than $m$ links, a connected cover must therefore use exactly $m$ stations and $m-1$ links. All links lie inside it. Counting incidences twice on internal sensing edges gives $2m-N$ such edges, zero for even rings and one for odd rings.

There are at least two stations incident to just one Bell link. Call these leaves.

- If a leaf has both sensing neighbors outside the cover, retain that leaf and its two neighbors. Group the remaining stations together. Only **one** Bell link crosses groups.
- Otherwise the two leaves must be the ends of the unique internal sensing edge. Retain both and their exterior neighbors. Group all remaining stations, including the interior of the cover. Exactly **two** Bell links cross to that group.

[RingGraph.saturated](../../explainer/index.html#proof/RingGraph.saturated) proves the count. [RingWiring.network](../../explainer/index.html#proof/RingWiring.network) constructs the two incidence patterns without assuming an optimal placement of pairs.

**Files** [RingGraph](RingGraph.lean) · [RingCut](RingCut.lean) · [RingWiring](RingWiring.lean) · [RingMissing](RingMissing.lean) · [RingCube](RingCube.lean) · [RingParity](RingParity.lean) · [RingUncovered](RingUncovered.lean)

## 7. Reducing a whole ring to sixteen words

The lower bound needs only sixteen signal words and two independently variable groups of local inputs. The crucial step is to construct these inputs from physical registers, so that a test is meaningful even when its endpoint bits disagree.

### Two geometries

Use $P,Q$ for the two exterior neighbors, called satellites. Letters on sensing edges denote binary digits. The grouped stations can be treated as a single laboratory. This only grants the receiver extra freedom.

- **One leaf.** Sensing edges $a,b$ form the chain $P,A,Q$. A Bell pair connects $A$ to group $C$. Use $x=ab$, $y=cd$.
- **Two leaves.** Sensing edges $a,t,b$ form the chain $P,A,C,Q$. A Bell pair connects each of $A,C$ to group $B$. Use $x=ab$, $y=td$.

In the first pattern $P$ sees $(a,c)$ and $Q$ sees $(b,d)$. The group sees the two distinct exterior edges $c,d$. Any remaining edges internal to the group can be tied to a chosen digit. In the second pattern both exterior edges, and all other edges in the group, use the **same** bit $d$. The group sees $d$, and the satellites see $(a,d),(b,d)$. This smaller slice already suffices in the odd case.

Read each pair of digits as a two-bit number from 0 to 3. All four chosen digits occur among the sensing edges, so the sixteen cells $z=(x,y)$ specify distinct words. Only $(0,0)$ and $(3,3)$ are constant. [RingGrid.word_injective](../../explainer/index.html#proof/RingGrid.word_injective) proves the separation.

### Build the columns

Partition the Bell assignments into bits crossing laboratories and bits private to one laboratory. A laboratory label consists of its visible sensing digits, its halves of crossing links and the private assignment. Distinct labels give distinct local basis columns. The proof checks both claims from the actual incident registers, including when the group contains many stations.

Restrict the product of local effects to these orthogonal columns. Contract private Bell bits against their normalized uniform vector. This is a compression, so positivity is preserved and trace cannot increase. A scaled identity restricts to the same scaled identity. For a terminal product row the corresponding contraction gives its amplitude. The bijection on Bell bits factors the normalization correctly.

With the crossing Bell factors $1/\sqrt2$ absorbed in the grouped row, the two terminal amplitudes have the forms

$$
 A_{ab}^{\mathsf T} C_{cd}\; P_{ac}Q_{bd},
 \qquad
 A_{ta}^{\mathsf T} B_d C_{tb}\; P_{ad}Q_{bd}.
$$

The vectors have two entries and $B_d$ is a two-by-two matrix. These are bilinear contractions of bra coefficients. [The amplitude identity](../../explainer/index.html#proof/RingBundle.Grouping.amplitude) is derived before imposing flatness. The [fourteen-word defect](../../explainer/index.html#proof/RingGrid.defect_bound) then follows from calibration.

### Why the off-code inputs exist

Let $T(z,w)$ use cell $z$ in the assisted laboratories and cell $w$ at the satellites. Only $T(z,z)$ is required to describe a signal word. For $z\ne w$ the labels can disagree on a shared edge. They still select legitimate physical register inputs. Completeness holds on those inputs too.

Each $T$ starts at $r$, averages back to its parent, and changes affinely when one station changes. [RingAssemble.covered_gap](../../explainer/index.html#proof/RingAssemble.covered_gap) combines this reduction with the next three steps. The [interactive grid](../../explainer/index.html#cost) shows the two smallest instances. The [prefix check](../../explainer/index.html#check/cost/check_ring_prefix) compares the compressed tests with full physical contractions.

**Files** [RingGram](RingGram.lean) · [RingProduct](RingProduct.lean) · [RingLabs](RingLabs.lean) · [RingCode](RingCode.lean) · [RingBundle](RingBundle.lean) · [RingPort](RingPort.lean) · [RingRouting](RingRouting.lean) · [RingDivide](RingDivide.lean) · [RingAssemble](RingAssemble.lean) · [RingTransfer](RingTransfer.lean) · [check_ring_prefix](check_ring_prefix.py)

## 8. Regular rows, dark rows and satellite swaps

At perfect score the fourteen ordinary entries of the calibrated amplitude table coincide. What can the two constant corners be? The answer forces weight onto outcomes invisible to all signals.

### Only two corner possibilities

Let $u,v$ be the two corner amplitudes and $c$ the common ordinary amplitude. Then $u+v=\sqrt2 c$. Call a flat row **regular** if $c\ne0$. Both physical factorizations force one corner to equal $c$.

**One link.** Every satellite entry occurs on an ordinary cell, so none can vanish on a regular row. Divide out row and column factors. The contraction over the two-valued Bell index has rank at most two. With $U=u/c$, $V=v/c$ and nonzero satellite ratios $X,Y$, the normalized table has the form

$$
 \begin{pmatrix}
 U&1&1&1\\
 1&X&1&X\\
 1&1&Y&Y\\
 1&X&Y&VXY
 \end{pmatrix}.
$$

The three-by-three minors force $(X-1)(Y-1)=0$. If exactly one ratio differs from one, two more minors force $U=V=1$, violating their sum. With both ratios one, $(U-1)(V-1)=0$. See [the reduction](../../explainer/index.html#proof/RingRows.normalize_rank) and [the minors](../../explainer/index.html#proof/RingCorners.regular_row).

**Two links.** Hold $(t,d)$ fixed and take the determinant $D_{td}$ of the two-by-two table indexed by $a,b$. It factors into a function of $t$ and a function of $d$, because both satellite row and column factors occur once. Thus

$$
 D_{00}D_{11}=D_{10}D_{01}.
$$

The right side vanishes on a flat row. The left is $(u-c)(v-c)c^2$. This proves [the same corner alternative](../../explainer/index.html#proof/RingRows.double_corner) without a satellite inverse.

On a regular row the other corner is $(\sqrt2-1)c$. If $c=0$, the corners are opposites. Such a row is **dark** if they are nonzero. All its signal responses vanish. Since each corner and each ordinary input must average to $r$, even an exactly flat ensemble would have to supply $(\sqrt2-1)r$ of each corner's weight on dark rows. This motivates looking for a path toward a dark outcome.

### Freeze the satellites

Use reference cell $z_*=(01,01)$ for one link or $(00,10)$ for two links, writing each index in binary. Define

$$
 \begin{aligned}
 A&=T((0,0),(0,0)),\\
 B&=T((3,3),(3,3)),\\
 q&=T(z_*,z_*),\\
 h_z&=T(z,z_*),\quad k_z=T(z_*,z).
 \end{aligned}
$$

The capital letters $A,B$ now denote weights. The satellites enter multiplicatively, giving [the swap identity](../../explainer/index.html#proof/RingRows.swap)

$$
 h_z k_z=T(z,z)\,q .
$$

With this particular choice of $z_*$ both frozen corner weights are at least $AB$. The products contain all satellite factors needed in the frozen corners. Each omitted factor is at most one. [RingBell.floors](../../explainer/index.html#proof/RingBell.floors) proves this even at mixed prefixes.

At a flat leaf $T(z,z)=q=|c|^2$ on ordinary cells. Thus $h_z+k_z-2q\ge0$, and equality requires $h_z=k_z=q$, including when $q=0$. This converts the off-code tests into control of the ordinary entries without division by a small probability.

**Files** [RingBell](RingBell.lean) · [RingPure](RingPure.lean) · [RingRows](RingRows.lean) · [RingCorners](RingCorners.lean)

## 9. A uniform loss from a single-row inequality

The draft considered a sequence of protocols and tried to identify the support of a limiting distribution. Here we choose constants before seeing any protocol. A near-perfect score would force a path that no local operation can follow.

### Turn equalities into stable bounds

On a compact set, suppose $d\ge0$ and $j$ are continuous, and $d=0$ implies $j\le0$. For each $\varepsilon>0$ there is a finite $C\ge0$ such that

$$
 j\le\varepsilon+C d .
$$

Indeed the open sets $j<\varepsilon+n d$ increase to cover the compact set. One suffices. [RingLimit.penalty](../../explainer/index.html#proof/RingLimit.penalty) needs compactness only for individual bounded arrays.

Let $s$ be the sum of the fourteen squared amplitude errors, bounded by $14N^2 H$. Over ordinary cells define

$$
 \begin{aligned}
 \sigma&=\sum_z(h_z+k_z-2q),\\
 L&=\sum_z|h_z-q|,\\
 g&=\frac{A+B}{2}-\frac34 q .
 \end{aligned}
$$

On the compact set of allowed terminal rows with $s=0$, the swap identity gives $\sigma\ge0$ and $\sigma=0$ implies $L=0$. A regular row has $g\le0$ by the corner formula. In the other case $q=0$ and $g=A=B\le1$.

Choose positive thresholds $\lambda,\tau$. Set

$$
 W=\min\left\{A,B,1-L/\tau,\max(0,1-q/\lambda)\right\}.
$$

At $s=\sigma=0$ we have $g\le W$. First apply the penalty lemma on $s=0$ with penalty $\sigma$ and slack $\eta/2$. Then apply it on all allowed rows with penalty $s$ and another $\eta/2$. [RingLimit.uniform_leaf](../../explainer/index.html#proof/RingLimit.uniform_leaf) gives fixed $K,C\ge0$ satisfying

$$
 g-\eta-K\sigma-C s\le W .
$$

The order matters. We only know the sign of $\sigma$ on the calibrated set.

### Carry the inequality through the tree

At a prefix, write $J$ for the conditional average of $14N^2 H$. Set $\eta=r/16$ and use [the thresholds in the next section](../../explainer/index.html#ring/10). The function

$$
 F=g-\eta-K\sigma-CJ
$$

averages back to its parent and satisfies $F\le W$ at every leaf. At the root all tests are $r$, so $F=3\eta-CJ$. If this were greater than $\eta$, some child would stay above $\eta$. Continue until a terminal record. The argument needs no common depth bound.

The inequalities $F\le A,B$ propagate from the leaves. So do both signed inequalities $F\le1\pm(h_z-q)/\tau$ for every ordinary cell. Every prefix on this path therefore has

$$
 A,B\ge\eta,\qquad |h_z-q|\le\tau .
$$

At a terminal record $F>0$ forces $q<\lambda$ by the last term in $W$. Initially $q=r\ge\lambda$. Somewhere a single step must cross the level. [The next section](../../explainer/index.html#ring/10) rules that out, even for a large jump.

Thus $F$ at the root is at most $\eta$. In particular $J_{\mathrm{root}}\ge\eta/(C+1)>0$. Combining this with [the energy identity](../../explainer/index.html#ring/5) gives a strict mean-score loss. [RingGap.uniform_gap](../../explainer/index.html#proof/RingGap.uniform_gap) quantifies over protocols **after** producing that loss. The compactness constants are existential, so these formulas do not supply a useful numerical value.

**Files** [RingLimit](RingLimit.lean) · [RingGap](RingGap.lean) · [RingStopping](RingStopping.lean)

## 10. Why even a large jump is impossible

A nearly optimal path must keep both constant inputs visible while the reference word fades. It cannot jump over the obstruction in one local measurement. The reason is linearity in the single factor that changes.

### Interpolate one step

Using $\eta=r/16$, fix

$$
 \begin{aligned}
 \beta&=\eta/8,&\epsilon&=\beta^2/8192,\\
 \lambda&=128\epsilon^2,&\tau&=64\epsilon^2 .
 \end{aligned}
$$

In particular $4096\epsilon<\beta^2\le\beta\le1$. Suppose $q$ crosses from $q_0\ge\lambda$ to $q_1<\lambda$, with both ends satisfying the bounds from [the selected path](../../explainer/index.html#ring/9). Replace the acting factor by its convex combination with coefficient $(q_0-\lambda)/(q_0-q_1)$. All other factors stay fixed. [Every test interpolates exactly](../../explainer/index.html#proof/RingLocal.interpolate_born), and the bounds at the ends persist by convexity. The intermediate effect only has to be a positive product effect.

At this point $q=\lambda$. Put $p_{xy}=h_{(x,y)}$. The corner bounds and ordinary-cell deviations imply

$$
 \begin{aligned}
 p_{00},p_{33}&\ge\eta^2=64\beta^2,\\
 64\epsilon^2\le p_{xy}&\le256\epsilon^2 \quad\text{at ordinary cells},\\
 p_{xy}&\le1\quad\text{everywhere}.
 \end{aligned}
$$

### Mixed effects still impose rank constraints

[RingBell.physical](../../explainer/index.html#proof/RingBell.physical) factors each positive local block into Gram rows. With the satellite inputs frozen, each weight is a sum of squares of at most sixteen contracted components. A weight at least $64u^2$ forces a component of modulus at least $2u$. Each ordinary component is at most $16\epsilon$.

**One link.** Pick large components at $(0,0),(1,1),(3,3)$. Each uses a different row and column index, so we can keep these choices in one amplitude matrix by choosing a local Gram row per index on each side. The resulting matrix factors through a two-valued Bell index. Its three-by-three determinant must vanish. Yet the diagonal product has modulus at least $8\beta^2\epsilon$ and the other five products together are at most $5(16\epsilon)^2$. This is impossible. See [RingTensor.no_one](../../explainer/index.html#proof/RingTensor.no_one).

**Two links.** Use the four two-by-two slices indexed by $(t,d)$ from [the corner argument](../../explainer/index.html#ring/8). Pick large components on the two diagonals of slices $00$ and $11$, one corner and one ordinary entry per slice. The endpoint Gram rows can again be chosen independently. Each slice now needs one shared hub row that works on both entries.

If either candidate hub row meets both lower bounds $\beta,\epsilon$, use it. Otherwise use their sum. The reverse triangle inequality retains both bounds since each winning component started at twice its required size and the other was too small. This raises the ordinary upper bound to $32\epsilon$. The same hub choice for each $d$ is used in both slices that involve it.

The determinants $D_{00},D_{11}$ now have modulus at least $\beta\epsilon-(32\epsilon)^2>2(32\epsilon)^2$. Each cross determinant is at most $2(32\epsilon)^2$. This contradicts $D_{00}D_{11}=D_{10}D_{01}$. See [the shared row](../../explainer/index.html#proof/RingTensor.combine) and [RingTensor.no_two](../../explainer/index.html#proof/RingTensor.no_two).

[RingCrossing.Cut.no_jump](../../explainer/index.html#proof/RingCrossing.Cut.no_jump) closes the contradiction. Everything takes place at a fixed positive level. No limiting support, inverse of a small matrix or rank-one prefix assumption is needed.

**Files** [RingLocal](RingLocal.lean) · [RingCrossing](RingCrossing.lean) · [RingTensor](RingTensor.lean)

## 11. Why the triangle needs one pair

For three stations the lower-bound argument changes. Three selected flips can reach the full word. Without an auxiliary pair, reshuffling three copies of a physical input gives a different contradiction.

### One missing bit per station

With no Bell links every station misses the opposite sensing bit. For a calibrated row with common nonzero ordinary amplitude $c$, the parity identity now gives

$$
 b_\varnothing c^3=c^3 b_E .
$$

Together with the central response this gives $b_\varnothing=b_E=c/\sqrt2$. Put $q=|c|^2$ and $a=|b_\varnothing|^2=q/2$.

### Rearrange the three singleton inputs

Take the three words with exactly one flipped bit. At each station exchange the first copy with the copy whose flipped bit is invisible there. The first resulting physical input is the all-zero word. The remaining two inputs can have mismatched endpoint labels. Denote their weights by $S,T$.

The local factors have only been permuted, so the product of all three squared amplitudes is unchanged. [RingTriangle.triple](../../explainer/index.html#proof/RingTriangle.triple) gives $aST=q^3$. Thus $ST=2q^2$ and

$$
 S+T\ge 2\sqrt2\,q\ge\tfrac52q .
$$

When $q=0$ the last inequality follows directly from positivity. The excess $\tfrac52q-S-T$ is therefore nonpositive on all flat rows. Wordwise calibration preserves these squared weights, including the two rearranged inputs.

### The reference experiment disagrees

Each of $S,T,q$ starts at $r$, so the root excess is $r/2$. The compact penalty bound with slack $r/4$ forces positive energy. [RingResult.triangle_gap](../../explainer/index.html#proof/RingResult.triangle_gap) excludes zero pairs even after randomization and closure. [RingResult.three](../../explainer/index.html#proof/RingResult.three) combines this with the finite one-pair receiver.

This proof uses product rows and off-code inputs. The [earlier argument](../../explainer/index.html#readout) in Paper II used a partial transpose.

**Files** [RingTriangle](RingTriangle.lean) · [RingTriangleGap](RingTriangleGap.lean)

## 12. A finite receiver using N − 2 pairs

The upper bound requires a complete measurement and a legal way to realize it. Lean constructs both. Everything works on a finite alphabet of phases.

### A joint measurement

Choose one of the four quarter-turn phases at each station, giving $4^N$ labels $z$. For each label take the row

$$
 \begin{aligned}
 b_s(z)&=4^{-N/2}w_s\chi_s(z),\\
 w_s&=\begin{cases}
  1/\sqrt2 & s\in\{\varnothing,E\},\\
  1 & \text{otherwise}.
 \end{cases}
 \end{aligned}
$$

Report $U_i=z_i/z_{i^+}$. Corrected responses agree across every flip. Summing over the four choices per station makes distinct word columns orthogonal, except for the constants. On those two columns the sum gives the projector onto their symmetric combination. Add the single row

$$
 b^-=(\langle\varnothing|-\langle E|)/\sqrt2 .
$$

It completes the identity and has zero signal response. [RingReceiver.complete](../../explainer/index.html#proof/RingReceiver.complete) and [RingResult.joint_attains](../../explainer/index.html#proof/RingResult.joint_attains) prove completeness and simultaneous attainment. A dark outcome is part of the apparatus even when it is never observed on a probe.

### A complete physical measurement

Lift each word effect $A_j$ to $V A_j V^\dagger$ using the [isometry](../../explainer/index.html#ring/2). These sum to $VV^\dagger$. Add one more outcome $I-VV^\dagger$, the projection onto unused physical directions. The dark row above lives **inside** the word space. This extra null outcome lies **outside** it. [RingJointLift.full](../../explainer/index.html#proof/RingJointLift.full) proves physical completeness, and [RingResult.joint_physical](../../explainer/index.html#proof/RingResult.joint_physical) gives the scores on the original states for every placement of the pairs. To compare this finite measurement to arbitrary outcome spaces, sum its effects over each event. This defines a positive matrix measure. The [finite-family identity](../../explainer/index.html#proof/RingBenchmark.from_family) recovers exactly the sum of the Born-weighted scores, including the null outcomes. Thus the unrestricted score set has a [greatest element](../../explainer/index.html#proof/RingResult.greatest) in the componentwise order. The next step implements the same optimal scores with separated laboratories.

### Give one station the logical word

Choose a hub $h$. It already holds bits $s_h$ and $s_{h^-}$. For each of the other $N-2$ edge indices $i$ give station $i$ one extra Bell pair to $h$.

1. Each nonhub station measures its local registers in a sign and parity basis. The two sign bits contribute $(-1)^{r_1s_i+r_2s_{i^-}}/2$. At a sender the parity message fixes the link bit to the outgoing signal bit plus a known offset modulo two.
2. The hub now holds two direct bits and all remaining bits with known offsets. For each possible live record, this is a bijection between words and hub basis labels. It corrects the signs and relabels the joint frame accordingly.
3. In the sum over auxiliary assignments each word has exactly one surviving assignment on a live record. Impossible records have zero amplitude. The induced row on a live record is the desired joint row times the word-independent scalar $2^{-(N-2)/2}2^{-(N-1)}$.

[RingSend.frame](../../explainer/index.html#proof/RingSend.frame) proves completeness on the padded input. [RingConcentrate.induced](../../explainer/index.html#proof/RingConcentrate.induced) proves the coherent amplitude identity, which is stronger than checking the probabilities of individual basis words. [RingResult.construction](../../explainer/index.html#proof/RingResult.construction) supplies an actual finite protocol.

### An independent calculation

The [receiver check](../../explainer/index.html#check/cost/check_ring_receiver) recomputes the frame, the phase-averaged edge scores and the transfer for every live sender record on rings of size 3 through 6. It checks 32, 256, 2,048 and 16,384 records respectively. This exercises the construction on small rings. The general upper bound follows from the formal proof.

**Files** [RingFrames](RingFrames.lean) · [RingQuarter](RingQuarter.lean) · [RingReceiver](RingReceiver.lean) · [RingJointLift](RingJointLift.lean) · [RingStar](RingStar.lean) · [RingSend](RingSend.lean) · [RingConcentrate](RingConcentrate.lean) · [check_ring_receiver](check_ring_receiver.py)

## 13. Randomization, limits and unfinished runs

There are three different limits to check. A protocol may use a continuum of outcomes, the experimenter may vary the protocol from run to run, or a single adaptive procedure may run for an unbounded number of steps. Each has a separate argument.

### A single gap over placements and protocols

For a fixed ring let $\mathcal F_k$ be the edge-score vectors of finite experiments using at most $k$ pairs, and let

$$
 \mathcal L_k=\overline{\operatorname{conv}(\mathcal F_k)} .
$$

There are only finitely many indexed placements below $m=\lceil N/2\rceil$, even allowing repetitions. For each, [the missing-cover proof](../../explainer/index.html#ring/6) or [the crossing proof](../../explainer/index.html#ring/10) gives a positive gap independent of the protocol. Take the minimum over placements. For each fixed $N\ge4$ the result is

$$
 \begin{gathered}
 \exists\,\delta>0\quad\forall k<m\quad\forall x\in\mathcal L_k,\\
 \frac1N\sum_i x_i\le M_N-\delta .
 \end{gathered}
$$

The right-hand condition defines a closed convex half-space. It survives arbitrary finite mixtures, closure, and integration of measurable integrable choices under a probability law. [RingResult.gap](../../explainer/index.html#proof/RingResult.gap) has this quantifier order. [RingResult.no_optimal_sequence](../../explainer/index.html#proof/RingResult.no_optimal_sequence) even allows changing budgets below threshold. The gap may depend on the ring size.

Each edge remains bounded by $M_N$. Hence [equality of the mean](../../explainer/index.html#proof/RingResult.mean_iff) is equivalent to equality on every edge. A finite experiment incurs positive loss below threshold, and an entire sequence cannot wash that loss away.

### Must a sequence change its pair layout?

No. Suppose the constant target $T_i=M_N$ belongs to $\mathcal L_k$. For every $\epsilon>0$ some **finite** protocol has mean greater than $M_N-\epsilon/N$. Otherwise the closed half-space given by that upper bound on the mean would also contain $T$, a contradiction. The deficits are all nonnegative, so

$$
 \begin{aligned}
 \|T-x\|_\infty &\le \sum_i (M_N-x_i)\\
 &=N(M_N-\operatorname{mean}x)<\epsilon .
 \end{aligned}
$$

[RingResult.distance](../../explainer/index.html#proof/RingResult.distance) proves the inequality. Thus $T$ is already in the [closure before randomization](../../explainer/index.html#proof/RingResult.target_closure). There are finitely many ways to assign up to $k$ pairs. The closure of their union is the union of their closures. Hence one fixed layout supports a sequence of finite protocols approaching the optimum on **every** edge. The converse follows by inclusion.

This [equivalence](../../explainer/index.html#proof/RingResult.fixed_allocation) concerns the optimum. It allows different local measurements along the sequence. The [operational criterion](../../explainer/index.html#proof/RingResult.operational_iff) expresses both sides in terms of physical experiments on the original qubits. It gives no finite attainment theorem for a general $N$ at the minimum limiting budget.

### One procedure with no predetermined last round

Continuous outcomes on well-founded trees admit [finite score replacement](../../explainer/index.html#ring/4). A procedure that can revisit records requires another argument. Each record either reports or specifies a station, a complete local operation and a successor record. Require the continuation masses and edge scores at each finite cutoff to be almost everywhere strongly measurable in the next outcome. Local memory is finite dimensional at each record.

At cutoff $n$, report a fair random choice of two opposite phases on every unfinished branch. This contributes zero in expectation while keeping the trial in the denominator. [RingMachine.finite](../../explainer/index.html#proof/RingMachine.finite) gives a finite realization for this score vector $x_n$.

Let $p_n$ be the true prior-averaged probability of completion by then. For $m\ge n$, conservation and the bound on the absolute cosine give

$$
 \begin{gathered}
 0\le p_n\le p_m\le1,\\
 |x_{m,i}-x_{n,i}|\le p_m-p_n .
 \end{gathered}
$$

Thus $p_n$ and $p_n+x_{n,i}$ are bounded increasing sequences. Their difference converges. [The tail estimate](../../explainer/index.html#proof/RingMachine.tail_at_root) is

$$
 |x_{\infty,i}-x_{n,i}|\le p_\infty-p_n\le1-p_n .
$$

[RingResult.indefinite](../../explainer/index.html#proof/RingResult.indefinite) places that limit in $\mathcal L_k$. For almost sure termination $p_n\to1$. If some runs never report, this definition gives them zero contribution. It never divides by the completion probability.

What if the receiver uses an entire infinite record to choose an angle, and no cutoff is its final answer? The [next argument](../../explainer/index.html#ring/14) treats this as a separate scoring rule.

**Files** [RingCost](RingCost.lean) · [RingMass](RingMass.lean) · [RingMachine](RingMachine.lean) · [RingTail](RingTail.lean)

## 14. Reports on infinite records

Imagine a station sending one digit of its observation each round. An angle defined by the entire string might never be announced at a finite step. Its score need not be zero. Can such a report avoid the resource bound? [RingResult.transcript](../../explainer/index.html#proof/RingResult.transcript) proves the bound still applies when the report uses only information accumulated through physically realizable finite observations.

### Separate what exists from what can be read

Let one probability law $\mu$ describe the hidden phases $Z$ and the full history. The increasing family $\mathcal F_n$ describes the events the stations can distinguish by depth $n$. A report $U_i$ is a unit complex number measurable with respect to

$$
 \mathcal F_\infty=\sigma\!\left(\bigcup_n\mathcal F_n\right).
$$

In particular the estimator cannot look up $Z$ in the underlying sample. For each $n$, require a physical realization of the observation $\mathcal F_n$ on this same law and with the same initial pair placement. The realizing trees may vary with $n$.

1. At a terminal record all visible events have fixed truth values up to null sets. The hidden phases can still vary. Their unnormalized law must integrate every continuous phase test against the Born weight of this record times the independent uniform prior.
2. At a local step a station uses a complete instrument, and the child laws integrate to the parent law. The [conservation identity](../../explainer/index.html#proof/RingMass.conserve_test) passes every continuous test up the tree. This implies [the independent uniform phase law](../../explainer/index.html#proof/RingRecord.Prefix.prior_law) at the root.
3. Any report that reads this finite observation is constant almost surely at each leaf. Integrating upward with the child laws and using [finite replacement](../../explainer/index.html#ring/4) gives [a finite physical protocol](../../explainer/index.html#proof/RingRecord.Prefix.realize) with the same scores. Conversely, a [finite experiment gives a law](../../explainer/index.html#proof/RingHistory.experiment) on phases and reports, with only the reports visible. [RingResult.history](../../explainer/index.html#proof/RingResult.history) states the two directions together.

These conditions on observations make no assumption about convergence of the scores.

### Predict the final report using finitely much information

Choose the principal angle $a_i=\arg U_i$. It is measurable and bounded in absolute value by $\pi$. At depth $n$ use

$$
 \begin{aligned}
 b_{n,i}&=\mathbb E_\mu[a_i\mid\mathcal F_n],\\
 U_{n,i}&=\exp(\mathrm i b_{n,i}).
 \end{aligned}
$$

The angle is a convenient bounded real coordinate. Averaging the complex reports directly could give zero, which has no direction. Our [finite predictions](../../explainer/index.html#proof/RingTranscript.observable) always have modulus one and can be read at depth $n$.

By the upward martingale convergence theorem, $b_{n,i}$ converges almost surely to $a_i$, since $a_i$ is measurable for the generated information. The exponential is continuous. Thus [the predicted directions converge](../../explainer/index.html#proof/RingTranscript.predict) even at the branch cut of the original angle. Every cosine lies between $-1$ and $1$. [Dominated convergence](../../explainer/index.html#proof/RingTranscript.converges) now gives convergence of all expected edge scores. Each approximant comes from a finite protocol with the stated budget. The limiting vector lies in $\mathcal L_k$ from [section 13](../../explainer/index.html#ring/13).

### A full record with a nonzero score

The [interactive example](../../explainer/index.html#cost) compares the two scoring rules. Run the optimal four-station receiver. Keep its record, then announce independent fair bits forever. Set $a=\pi/4$. Interpret the bits as a uniform offset $V$ in $[-a,a]$. The final report rotates each initial direction by $V$. There is no finite declaration. The cutoff convention gives zero. The report using the entire string scores

$$
 M_4\,\mathbb E\cos V=M_4\frac{\sin a}{a}\approx0.496774
$$

on each edge. This follows by independence and $\mathbb E\sin V=0$.

After $n\ge1$ bits the offset lies in one of $b=2^n$ equal intervals. None crosses a principal-angle discontinuity in its interior because the initial reports are quarter turns. Predicting the angle gives the midpoint of the interval. Averaging the midpoint phases by the geometric sum gives

$$
 S_n=M_4\frac{\sin a}{b\sin(a/b)}.
$$

With no bits, an initial direction of $-1$ is special. The principal angle lies equally on the two sides of the cut, so its conditional mean is zero. This reverses that report. All other initial reports are unchanged. Exactly one quarter of the bright labels report $-1$ on any given edge. Each bright label contributes equally to the optimum by alignment, so $S_0=M_4/2$.

| Offset bits | Predicted score |
|------------:|----------------:|
| 0 | 0.275888 |
| 1 | 0.509775 |
| 2 | 0.499980 |
| 4 | 0.496973 |
| 8 | 0.496774 |

Convergence need not be monotone. The [numerical check](../../explainer/index.html#check/cost/check_ring_receiver) uses the receiver's full joint probabilities, computes conditional means at nine depths and checks the infinite score by quadrature. This example illustrates the general Lean convergence theorem. The example's formulas are derived here and checked numerically.

### Boundaries of the claim

The [cutoff argument](../../explainer/index.html#proof/RingResult.indefinite) starts with a local machine and gives zero to unfinished trials. The full-record result permits genuine reports on paths that never stop. It takes a common probability law with the specified finite observations as input. It does not construct that law for every proposed infinite process or permit additional information at infinity.

Both arguments use the balanced independent probes, preassigned ideal pairs, finite-dimensional local registers at each operation and unconditional cosine scores. They leave out postselection, infinite-dimensional local memory, adaptive acquisition of new shared resources, other phase priors and other probe states. The gap is qualitative. [The next section](../../explainer/index.html#ring/15) sharpens the bound for six.

**Files** [RingRecord](RingRecord.lean) · [RingHistory](RingHistory.lean) · [RingTranscript](RingTranscript.lean)

## 15. Six stations require four Bell pairs

[The exact threshold](../../explainer/index.html#proof/RingResult.six_threshold) holds for **every** cyclic ordering of six stations. With at most three preassigned pairs, the mean score stays a positive distance below $M_6=1/2+(\sqrt2-1)/32$. Four suffice in one finite protocol. The first unsettled case in this series is now seven stations.

### Why excluding a sequence is enough

Assume the joint target belongs to the closed, randomized score set with budget three. [Fixed allocation](../../explainer/index.html#proof/RingResult.fixed_allocation) gives a single legal placement and a sequence of finite experiments converging on every edge. Applying [the general lower bound](../../explainer/index.html#proof/RingResult.lower) at the **actual** size of this placement forces exactly three pairs. The [physical reduction](../../explainer/index.html#proof/RingSix.approaching) then gives normalized local histories with root loss arbitrarily close to zero. In Lean this property is called `Near`. We will exclude it on every layout.

Here and below, the six sensing probes stay on the ring. A code such as 02 denotes an **additional** Bell pair between stations 0 and 2. All three pairs are indexed, so the same code may occur twice or three times.

### Two ways to check the list

There are $\binom{15+3-1}{3}=680$ multisets, in 74 classes under rotations and reflections. [Direct enumeration](../../explainer/index.html#check/cost/check_ring_six) counts each multiset once. The [Lean coverage proof](../../explainer/index.html#proof/RingSix.CompleteTable.good) takes a shorter route. Move a shortest link to 01, 02 or 03. There remain respectively 15, 9 or 3 possible links of at least that length. Take two with repetition, in either order. The [table](../../explainer/index.html#proof/RingSix.complete_table) has $120+45+6=171$ entries, with some symmetry duplicates. Ordinary kernel reduction verifies each witness. The theorem would still reject an incomplete or incorrect table if the enumeration program had a bug.

| Case | Multisets | What rules it out |
|:---|---:|:---|
| No connected cover | 504 | A missed edge for every component |
| Four or five laboratories | 144 | The sixteen-word obstruction |
| 02 03 25 | 6 | A middle cut and a determinant |
| 02 03 35 | 6 | A determinant |
| 02 03 04 | 6 | A dependence among three vectors |
| 02 03 24 | 12 | A common two-dimensional span |
| 02 04 24 | 2 | A trace identity and completeness |

For the first line, label each station by a sensing edge that misses it. If the labels agree across every Bell link, [every connected set has a single label](../../explainer/index.html#proof/RingSix.monochrome) and misses the named edge. [Section 6](../../explainer/index.html#ring/6) applies.

For the second line, group stations into the laboratories of [section 7](../../explainer/index.html#ring/7). For example, the links 01, 03, 34 admit the assignment $C,C,P,A,A,Q$ in station order. The links 01 and 34 are private to different laboratories, while 03 crosses from C to A. The six sensing edges can read, in order, $c,c,a,a,b,d$. Each laboratory sees exactly the digits required by the four-bit experiment. For a five-laboratory example, 01, 03, 35 admit $A,A,P,B,Q,C$. Here two sensing edges carry the same selected digit $d$ at B. This is a restriction to sixteen physical input columns. It does not require copying an unknown quantum state. [One crossing](../../explainer/index.html#proof/RingSix.single_good) and [two crossings](../../explainer/index.html#proof/RingSix.double_good) both keep each internal Bell bit in the correct laboratory.

The final five rows require new arguments. [A chart](../../explainer/index.html#proof/RingSix.Placed.chart) identifies all six sensing bits and all eight assignments of three Bell bits, including unused local padding and the order of the incoming ports. Each sensing edge meets an assisted station. Call the other stations **satellites**. In the four trees they number two. In the triangle there are three.

### How the cases fit together

[Section 16](../../explainer/index.html#ring/16) and [section 17](../../explainer/index.html#ring/17) derive the exact limiting test common to all five layouts. The [four trees](../../explainer/index.html#proof/RingSix.tree_gap) fail it by [sections 18](../../explainer/index.html#ring/18) and [19](../../explainer/index.html#ring/19). The [alternating triangle](../../explainer/index.html#proof/RingSix.alternating_gap) needs the full measurement in [sections 20](../../explainer/index.html#ring/20) and [21](../../explainer/index.html#ring/21). This proves [exclusion](../../explainer/index.html#proof/RingSix.excludes).

Finally the complement of the closed score set for three pairs contains a ball of some radius $\rho>0$ around the target. All smaller budgets lie in that same score set. [The distance estimate](../../explainer/index.html#proof/RingResult.distance) gives a [mean deficit of at least $\rho/6$](../../explainer/index.html#proof/RingResult.six_gap). The [physical comparison](../../explainer/index.html#proof/RingResult.six_physical_gap) states the result against any greatest joint receiver directly on the occupation-basis input. The proof does not compute $\rho$. [The finite receiver](../../explainer/index.html#ring/12) supplies the matching upper bound.

**Files** [RingSixResult](RingSixResult.lean) · [RingSixPlace](RingSixPlace.lean) · [RingSixSort](RingSixSort.lean) · [RingSixTable](RingSixTable.lean) · [RingSixMiss](RingSixMiss.lean) · [RingSixDigits](RingSixDigits.lean) · [RingSixPrivate](RingSixPrivate.lean) · [RingSixGroups](RingSixGroups.lean) · [RingSixChart](RingSixChart.lean) · [RingSixPorts](RingSixPorts.lean) · [check_ring_six](check_ring_six.py)

## 16. An exact test at every positive level

At a dark outcome the two constant words can cancel. Looking only at that outcome loses the scale of all 62 other words. Instead fix a positive level $u$ for the ordinary weight and first let the **score deficit** tend to zero. We recover an exact product effect at that level. Only [afterwards](../../explainer/index.html#ring/17) will we take $u$ to zero.

### The two corners and the frozen inputs

A pure row has one local bra per station. For a six-bit word take the sum of their products over the eight assignments of the Bell bits. Here we omit the common factor $1/\sqrt8$ when testing weights. Keep the physical energy $H$ of [section 5](../../explainer/index.html#ring/5) unchanged. The common root weight is therefore $r=8$ times the earlier base weight.

[Zero energy](../../explainer/index.html#proof/RingSix.raw_level) lets us calibrate all ordinary amplitudes to one complex value $c$. It leaves the two constant amplitudes unchanged, with sum $\sqrt2 c$. Write $A,B$ for their squared moduli. The new geometric fact needed about bright rows is the following.

> If $c\ne0$, at least one constant amplitude is $c$.

The [trees](../../explainer/index.html#proof/RingSix.tree_fixes) and the [triangle](../../explainer/index.html#proof/RingSix.tri_fixes) give separate proofs, developed below. Since each calibration is a product of phases, [it can be put into the original local bras](../../explainer/index.html#proof/RingSix.align_basis).

Fix one ordinary word $y$ for which each satellite sees a constant pair of bits. Use 00 at both tree satellites and 00, 11, 00 around the triangle. Denote by $T(z,w)$ the tested weight when assisted sites use the labels of $z$ and all satellites use the labels of $w$. These are tests of the full input effect. A cross assignment need not be a probe word. Set

$$
 \begin{aligned}
 q&=T(y,y),\\
 g&=\tfrac12(A+B)-\tfrac34 q,\\
 \sigma&=\sum_{z\ \mathrm{ordinary}}\big(T(z,y)+T(y,z)-2q\big).
 \end{aligned}
$$

All three are linear in the joint effect. On zero-energy rows $q=|c|^2$. The satellites have no Bell indices, so their scalar factors [exchange](../../explainer/index.html#proof/RingSix.Screen.exchange) to give

$$
 T(z,y)T(y,z)=T(z,z)T(y,y)=q^2.
$$

Thus $\sigma\ge0$. If also $\sigma=0$, every summand vanishes and [every frozen ordinary weight equals $q$](../../explainer/index.html#proof/RingSix.Screen.frozen), even if $q=0$. A bright row has $A+B=(1+(\sqrt2-1)^2)q$ and hence $g\le0$. A dark row has $A=B$ and $g=A$. In both cases [each corner is at least $g$](../../explainer/index.html#proof/RingSix.Screen.corners_le). At the root all tested weights equal $r$, so $\sigma=0$ and $g=r/4$.

### The compact set that matters

Retain the **entire joint matrix** and one real loss coordinate at each prefix. At a terminal row this coordinate equals $H$. Let $S$ be the set of terminal data allowed by bounded local entries and unit reports. The product of these closed balls and circles is compact. Its image $S$ and the finite-dimensional convex hull of $S$ are compact as well. Every linear test of the recorded data obeys the prefix averaging rule. [Separation](../../explainer/index.html#proof/RingSix.hull_history) therefore puts every prefix in the hull.

Intersect that hull with the condition that the matrix be a tensor product of local Gram matrices having bounded factors. Call the resulting compact set $C$. It contains [every segment from a parent to its child](../../explainer/index.html#proof/RingSix.local_segment). Only one local factor changes, so mixing the two matrices still gives a product. Arbitrary mixtures of product matrices would not suffice here.

### First limit, with the level held fixed

Fix $0<u<r$ and put $\eta=r/16$. We claim that $C$ contains a point with $q=u$, $H=\sigma=0$ and $g\ge\eta$. Such a point may be obtained in a limit of data. It need not occur at a node of a given finite protocol.

Suppose it did not. Take the compact union of the terminal data with $q\ge u$ and the points of $C$ with $q=u$. On the union, $H\ge0$. At $H=0$ every positive-weight constituent in the hull has zero energy, so $\sigma\ge0$. At $H=\sigma=0$ we have $g\le\eta$ by the supposition on $C$ and the bright-row bound on $S$.

[Apply the compact penalty estimate twice](../../explainer/index.html#proof/RingSix.penalize). First on the zero-energy set find $a\ge0$ with $g-a\sigma\le2\eta$. Then on the whole union find $b\ge0$ with

$$
 g-a\sigma-bH\le3\eta.
$$

An arbitrarily accurate protocol starts **above** $3\eta$, since $r/4=4\eta$. Follow children keeping this linear test above $3\eta$. Such a path must end. It cannot end with $q\ge u$. If it crosses $u$ at a step, both endpoints have high test value and therefore so does the interpolated point at $u$. This contradicts the same upper bound.

This proves [the exact-level claim](../../explainer/index.html#proof/RingSix.Road.exact_level). Restricting the convex decomposition first to $H=0$, then to $\sigma=0$, gives [a mixture of ideal rows](../../explainer/index.html#proof/RingSix.Road.ideal_level). Both original corner weights are at least $\eta$, and all frozen ordinary weights are exactly $u$. These conclusions hold separately for **every** positive $u<r$ with the same $\eta$.

**Files** [RingSixScreen](RingSixScreen.lean) · [RingSixCalibrate](RingSixCalibrate.lean) · [RingSixHull](RingSixHull.lean) · [RingSixBody](RingSixBody.lean) · [RingSixLevel](RingSixLevel.lean) · [RingSixReach](RingSixReach.lean)

## 17. Keeping small amplitudes and the whole measurement

Choose levels $u\downarrow0$ and put $\epsilon=\sqrt u$. At each level the product effect from [section 16](../../explainer/index.html#ring/16) has local Gram factors $G_i$. Write $G=\bigotimes_i G_i$. For any tested input, the amplitude is now a vector of contractions indexed by the local Gram rows. Its squared norm gives the weight.

Two features must survive together. We need to see every small entry that affects a determinant, and we must know that the ideal rows account for the whole product effect. A single pure row would lose the second feature.

### A bounded representation of every ideal row

[A finite convex decomposition](../../explainer/index.html#proof/RingSix.bounded_hull) uses at most one plus the real dimension of the recorded data. Pad with zero weights. This number is fixed across levels, independently of the depths and branching of the protocols. Absorb the square root of each weight into a local factor of its pure row. Stack those product rows as a matrix $V$. Then $V^\dagger V=G^\dagger G$.

Use the tensor product $B$ of the local inverses on the support, so $GBG=G$ and $GB$ is an orthogonal projection. With $D=VB$,

$$
 DG=V,\qquad D^\dagger D=GB.
$$

For the first identity, $G(I-BG)=0$ forces $V(I-BG)=0$ by equality of Gram matrices. The second follows by substitution. Every entry of $D$ is bounded in modulus by one. Each row is a product. Divide each local factor by a largest entry, keeping their product as a single multiplier at one site. A zero product row can be replaced by zeros. This [bounds every local coefficient](../../explainer/index.html#proof/RingSix.pull) before the limit, even if $B$ grows without bound.

Consequently for any $x_i=G_i z_i$ we have

$$
 \sum_\ell\Big|\prod_i D_{\ell,i}x_i\Big|^2=\prod_i\|x_i\|^2,
$$

where $D_{\ell,i}$ is row $\ell$'s factor at site $i$. [The identity passes to the limit](../../explainer/index.html#proof/RingSix.Frame.limit) whenever the **outputs** $x_i$ are bounded. The input coefficients $z_i$ can include $1/\epsilon$. This point matters when an entire matrix block shrinks.

### One scalar test sees all the scales

Given finitely many contraction vectors, choose one bounded linear functional per site and use the same choices for all the vectors and all local Gram entries. We can arrange that every scalar output has magnitude comparable to the norm of its vector.

Here is the [finite avoidance argument](../../explainer/index.html#proof/RingSix.preserve). For each of a finite list of pairs $x,y$ combine two coordinates into $x+\lambda y$. Where $y=0$ or $x$ dominates $y$ by an unbounded ratio, there is no cancellation of the leading scale. Otherwise avoid the finitely many limiting values of $-x/y$. One complex constant works for the whole list. Repeat for the coordinates of one site, including every assignment at the other sites, then [repeat by site](../../explainer/index.html#proof/RingSix.generic). Bounded linear combinations in place of the chosen functionals keep all upper bounds. Hence tiny scalar tests imply that the entire corresponding vector is tiny.

Lean works in the field of complex sequences modulo a fixed ultrafilter extending the tails of the natural numbers. All the bounded arrays have simultaneous limits there. The symbols $x=O(y)$ and $x\asymp y$ mean that $x$ is $y$ times, respectively, a bounded factor or a bounded factor with nonzero limit. These [comparisons](../../explainer/index.html#proof/RingSix.below_total) include exact zeros. Division requires a separate nonzero check. The arguments can also be read by taking successive subsequences for the finitely many bounded ratios.

### What reaches the geometry

[The resulting test](../../explainer/index.html#proof/RingSix.Near.window) has the following properties.

- The two original corner amplitudes have size $\asymp1$. All local factors are bounded. Each core corner and each satellite factor used at either corner must therefore have size $\asymp1$.
- The reference $y$ uses only these constant satellite pairs. Freezing the satellites there leaves every ordinary amplitude of size $\asymp\epsilon$ and both corners of size $\asymp1$. We may divide out the common satellite factor.
- On each ideal row, frozen ordinary amplitudes have equal modulus. Before freezing, the ordinary amplitudes become equal after a product of single-bit phase corrections. The [complete family](../../explainer/index.html#proof/RingSix.exact_family) still preserves every squared norm in the displayed identity.

The tree contradictions use the first two conditions. In the triangle, the third will rule out the last possible scaling.

**Files** [RingSixScale](RingSixScale.lean) · [RingSixShadow](RingSixShadow.lean) · [RingSixPower](RingSixPower.lean) · [RingSixPull](RingSixPull.lean) · [RingSixFrame](RingSixFrame.lean) · [RingSixGeneric](RingSixGeneric.lean) · [RingSixObserve](RingSixObserve.lean) · [RingSixWindow](RingSixWindow.lean)

## 18. The two crossing layouts and the star

Each of the four tree geometries has four assisted stations, joined by three Bell links. Each link contributes a binary summation index. The [eight-term expansion](../../explainer/index.html#proof/RingSix.total_tree) splits into a contraction $F$ on the assisted stations times a scalar from each satellite. There are two questions for each geometry.

1. Can a calibrated bright row change **both** corner amplitudes away from $c$?
2. Can the frozen test have two corner amplitudes of order one and every ordinary amplitude of order $\epsilon$?

In each case both answers will be no. The first answer justifies [the gain estimate](../../explainer/index.html#ring/16). The second contradicts [its consequence](../../explainer/index.html#ring/17).

### The two paths with crossing sensing bits

For 02 03 25 take the Bell path in order 3, 0, 2, 5. For 02 03 35 take 2, 0, 3, 5. Let $t$ be the sensing bit shared by the second and last stations of the path and $s$ the one shared by the first and third. Write $a,x,y,b$ for the other sensing bits in path order. Before the satellite factors, summing over Bell indices gives

$$
 F_{ts}(x,y)_{ab}=L_s(a) M_t(x) N_s(y) R_t(b).
$$

The outer factors are a row and a column. Put $x=t,y=s$ and take the determinant $D_{ts}$ over $a,b$. It is a product of four determinants, each depending on $t$ alone or $s$ alone. Hence [the identity](../../explainer/index.html#proof/RingSix.bridge_sep)

$$
 D_{00}D_{11}=D_{01}D_{10}.
$$

At a frozen test the two diagonal determinants have size $\asymp\epsilon$ because one product in each has that size and the other is $O(\epsilon^2)$. The two off-diagonal determinants are $O(\epsilon^2)$. [The identity is impossible](../../explainer/index.html#proof/RingSix.no_bridge).

For a bright row on 02 03 35 the extra factors $P(x,a)Q(y,b)$ scale rows and columns, preserving the identity. On 02 03 25 the factors are $P(x,y)Q(a,b)$. They have no zero entries because every satellite label occurs in an ordinary word. Suppose both corners change. At $t=s=0$, view the array as a matrix with rows $(x,a)$ and columns $(y,b)$. Its rank before satellites is at most two across the middle Bell link. Yet division by the satellites gives a tensor product of two nowhere-zero reciprocal tables with one changed entry.

If both tables have rank two, changing one entry cannot lower rank four to two. If just one has rank two, the rank-one factor forces both the row and column spaces to omit the changed coordinate directions. Changing that entry raises rank two to three. Thus both tables have rank one. [Three explicit minors](../../explainer/index.html#proof/RingSix.changed_tensor) check this argument. The factors now separate and [the same identity applies](../../explainer/index.html#proof/RingSix.full_parallel). On the calibrated table the two cross determinants vanish, while the other two are $c(u-c)$ and $c(v-c)$ for corner amplitudes $u,v$. This forbids two changes.

### The two layouts with a leaf at station 3

For 02 03 04 and 02 03 24 use $h=(x,y)$ at site 0, $(a,t)$ at 2, $(t,s)$ at 3 and $(s,b)$ at 4. Here $(x,a)$ and $(b,y)$ are the pairs seen at the isolated sites 1 and 5. Write $h_i=(i,i)$, $\bar i=1-i$. After division by the satellite entries, a calibrated bright row has the form

$$
 F_{ts}(h)_{ab}=(u_x)_a(v_y)_b+D.
$$

The correction $D$ equals $\Delta_i$ when $t=s=a=b=i$ and $h=h_i$. It is zero everywhere else. Both background vectors have no zero entries. At the selected prefixes with satellites frozen, we instead use a scalar contraction where the two corners have size comparable to one and every other entry size comparable to $\epsilon$. All local coefficients are bounded. We write $\asymp$ for comparability in absolute value by fixed positive constants along a sequence, and $O$ for the upper bound alone.

### The star 02 03 04

At each $h$, the hub supplies a linear map $G_h$ from a two-dimensional vector to a two-by-two matrix. Write

$$
 F_{ts}(h)=L_t G_h(w_{ts}) R_s .
$$

The rows of $L_t$ use $a$, the columns of $R_s$ use $b$. At a bright row with two nonzero changes all four outer matrices are invertible, by the determinants at $(i,i,h_i)$. A [linear dependence](../../explainer/index.html#proof/RingSix.equation) among $w_{00},w_{11},w_{01}$ yields

$$
 \begin{gathered}
 \alpha F_{00} X+\beta Y F_{11}=\gamma F_{01},\\
 X=R_0^{-1}R_1,\quad Y=L_0 L_1^{-1}
 \end{gathered}
$$

at every $h$. At the two mixed $h$, the equation forces $v_y^{\mathsf T}X$ proportional to $v_y^{\mathsf T}$ if $\alpha\ne0$, and $Y u_x$ proportional to $u_x$ if $\beta\ne0$. Thus at each constant $h$ all background terms are proportional. The extra term at $h_0$ has column direction the first coordinate, forcing $\alpha=0$. At $h_1$ the extra term has row direction the second coordinate, forcing $\beta=0$. Then $\gamma=0$, impossible. This proves the [bright-row claim for the star](../../explainer/index.html#proof/RingSix.full_fan).

**At the crossing.** Put $l_t$ equal to the norm of row $\bar t$ of $L_t$, and $r_s$ to the norm of column $\bar s$ of $R_s$. The other row or column has size comparable to one by its large corner. Testing the two off-label indices gives $l_t r_s\gtrsim\epsilon$ for every $t,s$. Each outer matrix, after dividing its off-label row or column by that norm, has bounded inverse. Indeed its original determinant has size at least a constant times $\epsilon$ from the slice at $h_i$. If the off-label norm divided by $\epsilon$ tends to infinity, the normalized off-label vector is killed in the limit by the corner test, while the main vector is not. Otherwise the determinant estimate suffices. Passing to subsequences covers both possibilities.

Use the displayed dependence at every step, [normalizing the entire equation](../../explainer/index.html#proof/RingSix.Equation.normalize) so that the largest entry in $\alpha X,\beta Y,\gamma$ has modulus one. Write

$$
 \begin{aligned}
 X&=\begin{pmatrix}r_1 p_{00}&p_{01}\\ (r_1/r_0)p_{10}&p_{11}/r_0\end{pmatrix},\\
 Y&=\begin{pmatrix}q_{00}/l_1&q_{01}\\ (l_0/l_1) q_{10}&l_0 q_{11}\end{pmatrix}.
 \end{aligned}
$$

The matrices $p$ and $q$ and their inverses are bounded by the normalization just proved.

Use the equation at $h_0$ in row 0 and at $h_1$ in column 1. All terms except the one multiplying the large corner are $O(\epsilon)$. Thus the first row of $\alpha X$ and last column of $\beta Y$ are $O(\epsilon)$. In particular $\alpha p_{01},\beta q_{01}=O(\epsilon)$. The normalization bounds $\alpha p_{11}/r_0$ and $\beta q_{00}/l_1$. The last column of $p$ and first row of $q$ have norms bounded below. It follows that

$$
 |\alpha|\lesssim r_0,\qquad |\beta|\lesssim l_1 .
$$

The other two small entries give $\alpha r_1 p_{00}=O(\epsilon)$ and $\beta l_0 q_{11}=O(\epsilon)$. Using the first row of $p$ and last column of $q$ gives

$$
 |\alpha|r_1\lesssim\epsilon,\qquad |\beta|l_0\lesssim\epsilon .
$$

At least one of the two entries at position 10 of $\alpha X,\beta Y$ must stay away from zero along a subsequence. Otherwise divide the mixed $h$ equation by $\epsilon$. Entry 10 would force $\gamma$ to tend to zero. Entries 11 and 00 would then force $(\alpha X)_{11}$ and $(\beta Y)_{00}$ to tend to zero, contradicting the normalization. Thus

$$
 \begin{aligned}
 1&\lesssim |\alpha| r_1/r_0+|\beta|l_0/l_1\\
  &\lesssim \min(r_1,\epsilon/r_0)+\min(l_0,\epsilon/l_1).
 \end{aligned}
$$

Hence, after passing to a subsequence, either $r_1\asymp1,\ r_0=O(\epsilon)$ or $l_0\asymp1,\ l_1=O(\epsilon)$. [Exchanging the labels](../../explainer/index.html#proof/RingSix.fork) and using $w_{10}$ requires the reverse alternatives. Taking both on the same side is impossible. Taking them on opposite sides violates one of $l_t r_s\gtrsim\epsilon$.

[The star contradiction](../../explainer/index.html#proof/RingSix.no_fan) closes the third tree. The remaining path has two adjacent internal vertices and needs a different estimate.

**Files** [RingSixTrees](RingSixTrees.lean) · [RingSixPlane](RingSixPlane.lean) · [RingSixBasis](RingSixBasis.lean) · [RingSixPeak](RingSixPeak.lean) · [RingSixBridge](RingSixBridge.lean) · [RingSixMinor](RingSixMinor.lean) · [RingSixFan](RingSixFan.lean) · [RingSixFork](RingSixFork.lean) · [RingSixBright](RingSixBright.lean)

## 19. The path 02 03 24

Keep the labels of the [star argument](../../explainer/index.html#ring/18). Moving the Bell link 04 to 24 gives the path 3, 0, 2, 4. The contraction is

$$
 \begin{aligned}
 F_{ts}(h)_{ab}&=Z_{ts}(h) N_{t,a} R_{s,b},\\
 Z_{ts}(h)&=w_{ts}^{\mathsf T} M_h .
 \end{aligned}
$$

The four matrices $Z_{ts}$ have $h$ as row index and two columns. Together they span at most two dimensions.

### Bright rows

Suppose both changes are nonzero. Each $F_{tt}$ as a matrix from $h$ to $(a,b)$ has rank at most two. The background is a tensor product of two nowhere-zero two-by-two matrices. If both had rank two, a single entry change could not bring rank four down to two. If exactly one had rank two, the other would give a nowhere-zero factor in both row and column spaces. The changed coordinate lies outside both spaces, so the rank would rise from two to three. By the [one-entry lemma](../../explainer/index.html#proof/RingSix.changed_tensor) we can therefore absorb all background factors locally, making them one. Each diagonal block now has column space spanned by the constant h vector and the coordinate vector at $h_t$. This is also the column space of $Z_{tt}$. The two matrices are independent. For fixed $t$, the map from a two-component row z to $(z N_{t,a}R_{s,b})_{ab}$ is injective for both $s$. Indeed it is injective at $s=t$ by rank two, and both $R_s$ are invertible by the $a,b$ determinants at the corners. Thus $Z_{01}$ must be nonzero and constant in $h$. No combination of $Z_{00},Z_{11}$ does this because they have spikes at different $h$. [This proves the bright-row claim.](../../explainer/index.html#proof/RingSix.full_path)

### Rescaling a cross term

Write $Z_t=Z_{tt}$. Let $r_t=R_{t,t}$ and $R_{t,\bar t}=b_t v_t$ with unit $v_t$. The pair $r_t,v_t$ is a uniformly conditioned basis by the same corner determinant argument as for the star. Define

$$
 \begin{gathered}
 u_t=N_{t,t} r_t,\quad N_{t,\bar t} v_t=\ell_t w_t,\\
 p_t=\epsilon/(b_t\ell_t),\quad \|w_t\|=1.
 \end{gathered}
$$

The vector $Z_t u_t$ has a large entry at $h_t$ and all others of order $\epsilon$. Every entry of $Z_t w_t$ has size comparable to $p_t$, so $p_t$ is bounded. These two vectors imply that $u_t,w_t$ are also a uniformly conditioned basis. If $p_t$ tends to zero this follows by testing at $h_t$. Otherwise use $h_t$ and a mixed $h$. The two-row determinant of $Z_t$ there has size comparable to $p_t$.

The norm of $N_{t,\bar t}$ is $O(\ell_t)$. On $v_t$ this is the definition. On $r_t$ it is $O(\epsilon/p_t)=O(b_t\ell_t)$ by the last determinant estimate. For $s=\bar t$ put

$$
 Y_t=(b_s\ell_t/\epsilon) Z_{ts}.
$$

Each $Y_t$ is bounded. Indeed $Y_t N_{t,a}$ acts on $r_s$ with size $O(b_s\ell_t)$ and on $v_s$ with size $O(\ell_t)$. Test this with the two defining vectors $u_t,w_t$. Every row of $Y_t$ also has norm bounded below by testing $Y_t N_{t,\bar t}v_s$, whose entries have size comparable to $\ell_t$.

### Why the two diagonal matrices control the limit

Pass to limits. Each $Z_t u_t$ is a nonzero coordinate vector at $h_t$, up to scale. On $w_t$ the limiting $Z_t$ is either zero or nonzero at all $h$. Thus $Z_0,Z_1$ are independent. Indeed the image of $Z_s$ cannot contain the other coordinate vector, by looking at a mixed $h$. The limiting $Y_t$ still belongs to their span, because [the common span survives rescaling](../../explainer/index.html#proof/RingSix.pencil_mix). We have $Y_t u_t\ne0$ in the limit. Otherwise its expression as a combination would force the coefficient of $Z_t$ to vanish. It would have to be proportional to $Z_s$ with kernel containing $u_t$, whereas a rank-one $Z_s$ has zero mixed rows. Since $Y_t u_t=O(\ell_t)$, [both $\ell_t$ stay bounded below](../../explainer/index.html#proof/RingSix.Corridor.ell_strong).

There are just three possibilities for the two $b_t$ in the limit.

- If both stay positive, both $p_t$ vanish. Every combination of the two limiting $Z_t$ has zero mixed rows, impossible for $Y_t$.
- If both vanish, $N_{t,\bar t} r_t$ tends to zero. The functional given by any row of $Y_t N_{t,\bar t}$ kills both $r_t$ and $r_s$ in the limit but is nonzero on $v_s$. Thus $r_t$ and $r_s$ become proportional. Since $Y_t N_{t,t} r_s$ vanishes in the limit, so does $Y_t u_t$, impossible.
- If $b_t$ stays positive and $b_s$ vanishes, $Z_t$ is supported at $h_t$. The determinant of $N_{t,t}$ stays away from zero. In fact the determinant using rows $h_t$ and mixed $h$ and columns $b$ of $F_{tt}$ at $a=t$ has size comparable to $\epsilon$, and factors through determinants of sizes comparable to $p_t$ and $b_t$, with $p_t b_t=\epsilon/\ell_t$. Now $Y_t N_{t,t} r_s$ tends to zero, so the limiting $Y_t$ has rank one. Its value on $u_s$ is supported on $h_t,h_s$ by the span property, hence zero since all rows of this rank-one matrix are nonzero. This forces the coefficient of $Z_s$ to be zero, leaving zero mixed rows.

Together these cases [exclude the remaining path](../../explainer/index.html#proof/RingSix.no_path). Lean uses determinants as scales throughout. The conditioning argument above makes them comparable to the corresponding off-label norms. [The tree theorem](../../explainer/index.html#proof/RingSix.tree_gap) combines all four cases with their physical input charts and the common limiting argument.

**Files** [RingSixSlice](RingSixSlice.lean) · [RingSixPath](RingSixPath.lean) · [RingSixTurn](RingSixTurn.lean) · [RingSixTreeGap](RingSixTreeGap.lean)

## 20. The alternating triangle 02 04 24

Write the three assisted sites as A, B, C in cyclic order. These can be stations 0, 2 and 4. Each sees two private sensing bits. Label the two constants by 0 and 1 and the mixed pairs by 2 and 3. The three isolated sites see the pairs straddling these blocks. Before their scalar multipliers, every pure contraction is

$$
 T_{ijk}=\operatorname{tr}(A_i B_j C_k),
$$

where the matrices are two by two. Each matrix index labels a Bell bit. [Expansion of the trace](../../explainer/index.html#proof/RingSix.total_tri) sums the eight Bell assignments and includes the satellite factors outside the trace. We use the bilinear trace pairing, with no conjugation of the bra coefficients.

### Why a bright row changes only one corner

Suppose both exceptional entries differ from the common nonzero $c$. Divide out $c$. Each satellite has no zero entry because it also occurs in ordinary words. Up to single-site scalings the core would have to equal the product of three nowhere-zero two-by-two tables on the straddling bits plus two nonzero changes at 000 and 111. Each table is the reciprocal of the corresponding satellite amplitude. Call it active if it has rank two.

A site incident to any active table has [four independent slices](../../explainer/index.html#proof/RingSix.Active.independent). In a linear relation, first exclude the two exceptional positions among the other sites' labels. The background relation then holds everywhere because the two bits adjacent to this site can take any values while avoiding those positions. The table on the remaining two bits is nonzero and divides out. Both exceptional coefficients must therefore vanish. The two mixed-label slices are independent since they differ on the active bit. This proves the claim.

Thus if one table is active, at its two ends the four local matrices span the full matrix space. Slicing on the third site gives even matrix rank, twice the rank of its local matrix, by nondegeneracy of trace and the two independent columns in matrix multiplication. Yet its constant slice has rank three. The background has rank two from the active table. Its column and row spaces omit the corresponding coordinate vectors because each includes a nowhere-zero factor on the free bit at its end. Adding the single exceptional entry raises the rank by one. [This is impossible](../../explainer/index.html#proof/RingSix.Active.inactive).

With no active table, the proposed tensor is a sum of three products independent on every site, the background and the two spikes. Linear recombination at each site would give a three-term diagonal tensor. Here and below we use the following elementary fact.

### Two disjoint slices

Suppose three matrices at B and three at C are each linearly independent. Contracting a matrix $X$ at A with these triples cannot give rank one when $X$ is invertible. The pairing on four dimensions is then perfect and restricting to two hyperplanes retains rank at least two. For a rank-one $X$ the pairing uses a row of B and a column of C in suitable bases. Rank one of the result requires at least one of these two maps to have one-dimensional image. At B there is at most one row direction with that property. Two independent such rows would give dimension at most two for B's three matrices. The unique direction also fixes the B factor of the slice, up to scale. The same is true at C. Hence three rank-one slices with independent factors on both sides are impossible. In particular [a three-term diagonal tensor is impossible](../../explainer/index.html#proof/RingSix.diagonal). This [excludes two changed corners](../../explainer/index.html#proof/RingSix.Active.impossible) on a bright row.

If two slices supported at (0,0) and (1,1) respectively are both nonzero, the restricted direction occurs once at each end. The two rank-one X's must have independent left factors and independent right factors. If, for example, the B row direction were shared, its restricted image would force the same B factor in both slices. Independent changes of the two bond bases thus make these X's the matrix units $E_{00},E_{11}$. We can exchange the names of the two constants so that B's row zero and C's column one are the restricted directions. Their opposite row and column have two-dimensional image.

### Normalize the three mixed blocks

Return to [the tests at levels $u$](../../explainer/index.html#ring/17). Use the reference satellite labels 00, 11, 00. Choose the mixed label $2=01$ at each of A, B, C. Work with the simultaneous scalar test, with $\epsilon=\sqrt u$. Put $a,b,c$ equal to the largest entry magnitudes of $A_2,B_2,C_2$ respectively. They are positive since the contraction at 222 is nonzero. Normalize each of these three matrices by its own scale and put

$$
 d=\frac{\epsilon}{abc}.
$$

The normalized 222 entry has size $\asymp d$, so $d$ is bounded. A normalized ordinary entry has size comparable to $d$ times the product of the scales at the sites **without** label 2. The two corners keep their original size.

[Each limiting triple is independent](../../explainer/index.html#proof/RingSix.Rates.free). At A the first two matrices are distinguished by the corner tests 00 and 11. If $\epsilon/a$ tends to zero, the normalized third is nonzero and gives zero at both tests in the limit. Otherwise $b,c,d$ have nonzero limits, $a$ tends to zero and the 22 test distinguishes the third matrix from the other two. Cycle the argument through B and C.

### Could all three mixed blocks be too large?

Suppose $d$ tends to zero. Here $A_i,B_j,C_k$ are the three *normalized scalar* triples. Call a bounded matrix small if every entry is $O(d)$. A normal to the B triple will mean a bounded $X$ with $\operatorname{tr}(XB_j)=O(d)$ for every j. Its limit lies on a single complex line by independence of the three limiting matrices and nondegeneracy of the trace pairing.

If $P$ is such a normal with a nonzero limit, every other normal is a [bounded multiple](../../explainer/index.html#proof/RingSix.Normal.close) of $P$ up to a small matrix. Subtract a multiple canceling one entry where P has nonzero limit. If the remainder were large compared with $d$, dividing by its largest entry and taking a subsequence would give a second limiting normal, impossible. Also, if every $B_j X$ is small, $X$ is small. Otherwise the same rescaling gives a nonzero matrix killed on the left by three independent matrices, but the matrices killing a given nonzero vector have dimension two. The right-handed version holds as well.

Every $C_k A_2$ and $C_2 A_i$ is a normal to B because all normalized contractions involving a third label are $O(d)$. Choose $P=C_k A_2$ with nonzero limit, possible by the preceding observation applied at the limit. Choose $l\ne k$. We have $(C_l-\alpha C_k) A_2=O(d)$ for bounded $\alpha$. Multiply on the right by the adjugate of $A_2$. Independence of the limiting C matrices gives $\det A_2=O(d)$, and hence $\det P=O(d)$. Cycling gives the other two determinant bounds.

For each $j$ the two-by-two identity

$$
 P B_j P=\operatorname{tr}(P B_j)P-\det(P)\operatorname{adj}(B_j)
$$

makes the left side small. Replace the two copies of $P$ by arbitrary normals using proportionality up to small errors. In particular $C_k A_2 B_j C_2 A_i$ is small for all i,j,k. Remove the outer tests as above to get $A_2 B_j C_2=O(d)$. All $B_2 C_k$ and $B_j C_2$ are normals to A, and some $B_j C_2$ has nonzero limit. Therefore $A_2 B_2 C_k=O(d)$ for every k, giving $A_2 B_2=O(d)$. The [product estimate](../../explainer/index.html#proof/RingSix.Fade.product) holds cyclically.

Finally put $M=A_2 B_2 C_2$. Its determinant is $O(d^3)$ and so is every entry of $M^2=(A_2 B_2)(C_2 A_2)(B_2 C_2)$. Thus $\operatorname{tr}(M)^2=\operatorname{tr}(M^2)+2\det M=O(d^3)$. This [cubic bound](../../explainer/index.html#proof/RingSix.Fade.cubic) contradicts the lower bound of order $d^2$ on the squared 222 entry.

### Exactly one small block

At least one of a, b, c tends to zero. If two do, the limiting normalized tensor has only the two corners, the 222 entry and possibly two entries on the same fiber as 222, varying the remaining site. A change of basis removes those two entries since the 222 coefficient is nonzero. The resulting [three-term diagonal tensor is impossible](../../explainer/index.html#proof/RingSix.no_fiber). Thus exactly one tends to zero, say $a$, and it has order $\epsilon$. The [site selection theorem](../../explainer/index.html#proof/RingSix.Pattern.choose) gives the three cyclic possibilities. [Section 21](../../explainer/index.html#ring/21) excludes the remaining case.

**Files** [RingSixTriangle](RingSixTriangle.lean) · [RingSixTrace](RingSixTrace.lean) · [RingSixSpan](RingSixSpan.lean) · [RingSixPin](RingSixPin.lean) · [RingSixSpikes](RingSixSpikes.lean) · [RingSixActive](RingSixActive.lean) · [RingSixLoop](RingSixLoop.lean) · [RingSixSmall](RingSixSmall.lean) · [RingSixNormal](RingSixNormal.lean) · [RingSixRates](RingSixRates.lean) · [RingSixChoice](RingSixChoice.lean)

## 21. Why the last triangle case fails

By [section 20](../../explainer/index.html#ring/20), after cyclic rotation $A_2$ has size $\asymp\epsilon$. The other two mixed blocks have size $\asymp1$. The crucial move is to restore the complete family of rows at this point. A contradiction for the special scalar choice alone is unnecessary.

### Choosing the four entries

Keep $2=01$ at A and B, but now use $2=10$ at C. The new $C_2$ also has size $\asymp1$, since the new 222 contraction is still ordinary, of size $\asymp\epsilon$, and $A_2$ is already $O(\epsilon)$. The same independence argument works for the new triple. [The generic bound](../../explainer/index.html#proof/RingSix.ChainLimit.first_bdd) makes **every** entry of the full Gram block $A_2/\epsilon$ bounded.

Use bond bases in which the chosen limiting $A_0,A_1$ are $E_{00},E_{11}$, as in the disjoint-slice argument. First suppose the restricted B row has label 0 and the restricted C column has label 1. For the chosen scalar test, B row zero is supported at $j=0$ and proportional to a fixed row $p$. C column one is supported at $k=1$ and proportional to a fixed column $s$.

These restrictions also hold for any bounded choice of local row at B or C. For instance, fix the chosen C. Its columns zero span two dimensions. At mixed label 2 its column zero is nonzero since column one vanishes there and the third matrix is independent. The vanishing ordinary contractions against these columns force any B row zero to vanish off $j=0$ and to lie on the same line at $j=0$. Interchanging B and C gives the other assertion. [The substitution argument](../../explainer/index.html#proof/RingSix.ChainLimit.fitsB) uses the ordinary **vector** upper bound.

The C columns zero away from $k=0$ lie in $\ker p$. The B rows one away from $j=1$ annihilate $s$. We have $ps\ne0$, since otherwise these two lines pair to zero, contradicting the nonzero scaled 222 contraction. In a middle bond basis this gives

$$
 \begin{aligned}
 B_j&=\begin{pmatrix} b_0 [j=0]&0\\ b_1 [j=1]&P_j\end{pmatrix},\\
 C_k&=\begin{pmatrix} c_0 [k=0]&c_1 [k=1]\\ Q_k&0\end{pmatrix}.
 \end{aligned}
$$

Here brackets denote indicators. Each symbol represents a linear evaluation on the local Gram rows. The corner tests make $b_1,c_0$ nonzero for the chosen test. Call the relevant off-diagonal entry of $A_2/\epsilon$ by the name $g$, absorbing the frozen satellite factors. For $j\in\{1,2\}$ and $k\in\{0,2\}$ the limiting vector has [the decomposition](../../explainer/index.html#proof/RingSix.Pattern.cross)

$$
 \begin{aligned}
 L_{jk}&=S_{jk}+[j=1,k=0]\,T,\\
 T&=g\otimes b_1\otimes c_0,\\
 S_{jk}&=g\otimes P_j\otimes Q_k.
 \end{aligned}
$$

Each $L$ has norm one. The 222 test forces $g\ne0$. At three positions $L=S$. The product of the squared norms of $S_{12}$ and $S_{20}$ divided by that of $S_{22}$ gives $\|S_{10}\|^2=1$ as well.

### The measurement fixes the fourth entry

On each ideal row, the four outputs of $L$ have equal modulus. They also have [zero determinant](../../explainer/index.html#proof/RingSix.ChainLimit.determinant). To see why, before freezing, the calibration phases and satellite factors multiply the core to one common amplitude on ordinary words. The only satellite that could couple the row and column of this two-by-two array is the one between B and C. The B labels 11 and 01 have the same outgoing bit. Thus the factor depends on the column alone. For the opposite order of the constants, the C labels 11 and 10 instead agree on the incoming bit. Both orders satisfy [the same identity](../../explainer/index.html#proof/RingSix.band_minor). On dark rows the four frozen outputs already vanish.

If the common modulus is positive, three entries determine the fourth through that determinant. Since $S$ is a product, this forces $L_{10}=S_{10}$ on that row. If the common modulus is zero, $L_{10}$ vanishes. But $L_{10}$ and $S_{10}$ have the same total squared norm. [Completeness](../../explainer/index.html#proof/RingSix.ChainLimit.resolution) and [nonnegativity](../../explainer/index.html#proof/RingSix.sq_live) force $S_{10}$ to vanish on all those zero rows too.

Their difference therefore vanishes on the entire measurement. It is the product of three local factors with a nonzero simultaneous test, so it must have positive squared norm. [This contradiction](../../explainer/index.html#proof/RingSix.Resolved.impossible) rules out the final scaling and [the alternating triangle](../../explainer/index.html#proof/RingSix.alternating_gap).

Together with [the exhaustive reduction](../../explainer/index.html#ring/15), this proves $R_6=R_6^{\mathrm{fin}}=4$. The costs [through six stations](../../explainer/index.html#proof/RingResult.through_six) all equal $N-2$. No induction to larger rings is assumed. This is a result about the entanglement needed to **read** relative phases. It gives no direction of time to a stationary state.

**Files** [RingSixBand](RingSixBand.lean) · [RingSixOpposite](RingSixOpposite.lean) · [RingSixCross](RingSixCross.lean) · [RingSixTripod](RingSixTripod.lean) · [RingSixProbes](RingSixProbes.lean) · [RingSixResolution](RingSixResolution.lean) · [RingSixComplete](RingSixComplete.lean) · [RingSixTriangleGap](RingSixTriangleGap.lean)
