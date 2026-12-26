# Conditional evolution and the cost of remaining stationary

The two statements below address different explanations. The first tests actual output states against a specified subspace. The second explains tables of conditional observations without an output-state requirement. Conflating the two would make a static representation look like a physical intervention.

## 1. A general bound with arbitrary repair

Let $P$ project on any chosen allowed subspace of clock or apparatus $C$ and probe $S$ of dimension $d$. A reference $R$ of dimension $d$ tests arbitrary-input behavior. Leave the reference alone. For each reported label $j$ choose a candidate unitary $U_j$ on $S$ and test for the ray

$$
|u_j\rangle_{SR}=(U_j\otimes I)d^{-1/2}\sum_s|s,s\rangle.
$$

The target family and its calibration have to be specified independently of the score. Denote the unconditional, probability-weighted pass probability by $F$. All reports are included. The probability of passing an independent test of $P$ on an identically prepared output, ignoring all labels, is $s$. These tests need not commute and are not applied consecutively. Define

$$
\kappa(P)=\left\|\operatorname{Tr}_S(P)/d\right\|_\infty.
$$

**Claim.** Every such output obeys

$$
\boxed{\arccos\sqrt F+\arccos\sqrt s\ \ge\ \arccos\sqrt{\kappa(P)}.}
$$

In particular $F=1$ forces $1-s\ge 1-\kappa$, and $s=1$ forces $F\le\kappa$. The result remains valid for joint clock and probe operations with a private register of any dimension, conditional repairs and discarded systems, provided the final tests refer to the same physical factors and sector. It does not assert that all operations are realizable. $s$ reports sector membership, not preservation of the original state, stability against environmental perturbations or probability that the universe violates a law.

**Proof.** Put the reports in a classical register, with projection $J$ testing the indicated $|u_j\rangle$ in each block. Extend $P$ by identity. Sandwiching $P$ between two $J$'s contracts the probe against a maximally mixed marginal in every block, so $\|PJ\|^2=\|JPJ\|=\kappa$. Purify the output and normalize its projections onto $J$ and $P$ when both are nonzero. The absolute overlap between those vectors is at most $\sqrt\kappa$. Splitting them along the original vector and its orthogonal complement gives

$$\sqrt{Fs}\le\sqrt{\kappa}+\sqrt{(1-F)(1-s)}.$$

This proves the result, including zero cases by continuity. The geometry is the [Landau–Pollak inequality](https://arxiv.org/abs/1308.4029). The relevant reduction here is its state-independent evaluation for a maximally entangled probe test.

### Exactly what could evade the bound?

$\kappa=1$ holds if and only if the allowed space contains an entire product slice $|c\rangle_C\otimes S$. Indeed maximizing the partial trace asks for the mean of the $d$ acceptance probabilities on $|c\rangle|j\rangle$. Each is at most one. Equality forces every vector in that slice to be allowed.

If the solution space has dimension exactly $d$, this slice exhausts it. A clock-only reader on it cannot give distinct unitary branches. All clock outcomes simply scale the same material state. Also, for **any** isometry $W$ encoding a $d$-dimensional input onto this sector, $\kappa$ is the largest eigenvalue of the unconditioned probe and reference state $J_0$ for the encoded maximally entangled input. Its complementary clock state is $\operatorname{Tr}_S(P)/d$ and the two reductions of a pure state have the same nonzero spectrum.

For an exact unitary ensemble already accessible by a clock measurement, this bound on return is sharp with an unrestricted external output register. Measure with that same set of effects and replace the clock by a maximizing $|c\rangle$. The returned weight equals $\kappa$ in every branch because the probe is maximally mixed on this test. A reset or an uncounted external record can require resources. This is an upper benchmark.

**A spectrum version.** If the exact conditional transformation rays are mutually orthogonal with probabilities $p_j$, their mixture has largest eigenvalue $\max p_j$. Its rank-$d$ encoding therefore loses at least $1-\max p_j$ on perfect readout. This gives a falsifiable claim whenever an actual apparatus is required to stay in this original sector.

## 2. Tight result for the pair constraints

For the law in [Time.md](Time.md), the reduced operator on the clock in the formula is $I/d$. At $F\ge1/d$ the greatest possible sector acceptance is

$$s_{\max}(F)=\frac{(\sqrt F+\sqrt{(d-1)(1-F)})^2}{d}.$$

This entire frontier is attainable by measurements confined to the clock, with no contact with the probe. For a flat orthonormal reading basis with projectors $Q_j$, use one matrix for each outcome,

$$K_j=\big[(a-b)I+d b Q_j\big]/\sqrt d,\qquad
a=\sqrt{s},\quad b=\sqrt{(1-s)/(d-1)},\qquad s\in[1/d,1].$$

The equality $(a+(d-1)b)^2+(d-1)(a-b)^2=d$ proves completeness on each basis vector. All diagonal entries of $K_j$ in the original copying basis are $a/\sqrt d$. Projection back onto matching clock and material bits keeps exactly these entries, giving survival $s$ for every logical input. The target score is $(a+(d-1)b)^2/d$ by contraction with the entangled test input. This saturates the angular bound.

| Test on the four-level example | Consequence |
|---|---:|
| Perfect score in one reader | Exactly 75% minimum departure |
| Both readers equally good at the common archive ceiling | 48.7786% minimum departure in each |
| Mean score strictly above the archive ceiling | More than 48.7786% departure in at least one reader |
| Original sector preserved exactly | At most 25% score |

The shared archive ceiling uses the fixed unconditioned marginal in [Time.md](Time.md). It should not be applied to an instrument that can replace that marginal unless it is independently rechecked. The sharp family above is clock-only and satisfies the marginal requirement.

**If the clock reading itself must remain repeatable**, a rank-one projective readout on $C$ retains $|w_j^*\rangle_C\otimes U_j|\phi\rangle_S$ on a conditional branch. As the input ranges freely this spans one full slice per label. The slices exhaust $C\otimes S$. An enlarged allowed sector within those same factors that contains every branch must be the entire space. More quantitatively the unconditional device state on the entangled test is $I/d^2$ after this direct readout, so a rank-$D$ allowed space accepts exactly $D/d^2$. Adding hardware, checking a smaller input family or moving the record off the clock changes this conclusion.

**The escape is real.** Enlarge $C$ by one level $|*\rangle$ and let the allowed space be the old code plus $|*\rangle\otimes S$. The operation matrices $|*\rangle\langle w_j^*|$ on the old clock preserve the desired unitary branches and return with certainty to the larger sector. An extra matrix projecting on the new level completes the operation. The report is external and the clock is no longer the pointer. If all alternatives must carry distinct permanent internal flags, the counting question in [Record.md](Record.md) applies under its hypotheses. This example assumes spare space and a specified action. It supplies no cause for occupying the old subspace, for using the action or for preferring the direction into the new one.

## 3. Exact static simulation of the entire conditional channel experiment

For a finite family of readers $x$ suppose complete probe tomography gives positive subnormalized channel matrices $J_{j|x}$ on $SR$, with

$$\sum_j J_{j|x}=J_0\quad\text{for every }x,\qquad \operatorname{Tr}_S J_0=I_R/d.$$

This uses the normalized maximally entangled convention. These two requirements are necessary for a fixed isometric encoding and measurements confined to its clock, with all reports counted. **They suffice as well.**

Diagonalize $J_0=\sum_a p_a|a\rangle\langle a|$ on its support and take $|\Omega\rangle=\sum_a\sqrt{p_a}|a\rangle_C|a\rangle_{SR}$. The reference marginal condition makes this the normalized vector of an isometry $W$ from an abstract $d$-dimensional input to $CS$, by expanding in the reference basis. For each reader put

$$E_{j|x}=(J_0^{-1/2}J_{j|x}J_0^{-1/2})^T$$

in that support basis. These are positive and sum to identity. Contraction on $C$ yields exactly $J_{j|x}$. The law $H=I-WW^\dagger$ has every $W\phi$ as a zero-energy solution, for all settings simultaneously. This is the purification construction of [Hughston, Jozsa and Wootters](https://doi.org/10.1016/0375-9601(93)90880-9) applied to [channel steering](https://arxiv.org/abs/1411.0397). It uses a generally nonlocal energy and specified reader effects. The worked example instead uses local matching penalties. Neither construction claims that the corresponding physical measurement remains in the sector.

Thus no amount of single-reader conditional state or process tomography satisfying these assumptions can disprove the unrestricted stationary alternative. This includes multiple incompatible reader settings, arbitrary reference tests, duration ratios and the group structures above. If the sums differ, a passive clock-only reading already fails. Other possibilities then include a material interaction, setting-dependent preparation, unnoticed selection or changed operational constraints. A difference alone cannot identify the origin of time.

## 4. A way to keep the question falsifiable

Use a fixed partition into physically named parts. Declare which contacts a resident can realize independently of the tested reports. Include every work register in tests of a closed device. Test these separately.

1. **Sampling.** Demand an unconditional target or witness change. For a binary sample $D$, target $T$ and report $M$, let $e_i=\Pr_i(T\ne M\mid D)$ and $b_i=|\Pr_i(M\mid D)-\Pr_i(M)|$. For two settings the absolute sampled target contrast is bounded by $|\Pr_1(M)-\Pr_0(M)|+\sum_i(e_i+b_i)$ by the triangle inequality. Subtract the nuisance terms before claiming any change of the report. This does not prove the cause of that change.
2. **Actual interaction.** Test arbitrary entangled probes and a setting-independent input. Challenge the contact with known omitted or altered couplings. A physical distinction between settings cannot be supplied solely by reweighting solutions. Audit whether restrictions on reverse controls follow from the same physics, as in [Controls.md](Controls.md).
3. **Measurement specifically.** Hold all other operational resources fixed, including disturbance of the clock at equal precision, and vary whether the record can be used. Use independent controls for disturbances that carry no readable answer. If the calibration itself forces an accessible record, there is no control with both that calibration and no record. A blocked access test then concerns access only.
4. **Succession and duration.** Require a common update on independently specified observable degrees of freedom, a reproducible scale from independent physical comparisons and a prediction that distinguishes the proposed creation mechanism from static solutions and ordinary dynamics. A chosen measurement basis, an assumed covariant flow, lab input and output roles, or a special low-entropy subspace must be accounted for separately.

These are standards for evidence. They do not presume every theory of time obeys the same definition. The no-go above rules out one route to proving the strong claim. It does not exclude emergent time in a theory with an additional physical principle that constrains the allowed interventions or changes their predictions.

[Geometry.lean](Geometry.lean) proves the projection-angle inequality for three unit vectors in a real inner product space, including the realification used here. [Clock.lean](Clock.lean) checks finite group and inequality reductions. [check_clock.py](check_clock.py) checks synthetic examples of the projection geometry and realization theorem as well as the four-label model. No experiment was run.
