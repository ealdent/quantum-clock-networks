# Can the reading be rebuilt from the entanglement of pairs of regions, with no shape given?

Part of [Which part of a quantum clock fixes the history?](../README.md) · 25 December 2026 · AI-assisted mathematics and verification · Unreviewed

**Only in special states, and there it is the state's own reading.** Give the rebuilding a state of the field and a list of regions, with no positions. In the lowest state every pair of regions fits one arrangement of the points, and it is the true one: thirty pairs of six points agree to within the error of the calculation, and the rays, the wedges and four pairs of pieces give one reading. The same holds in every relabelled lowest state, but there the pairs fit the relabelled arrangement, so the reading they give is not the diamond's: $-0.06$ or $+0.42$ against $+0.16$ at width $2L$ in the two cases computed. Put quanta in one mode, squeeze a mode or warm the circle, and the pairs fit no arrangement. With a hundredth of a quantum in the first mode the three readings already differ by 0.09, and the difference grows in proportion. So the entanglement carries a reading of its own when the state is the lowest state of some labelling, and that reading is the spacetime's only when the labelling is the spacetime's.

This is the second of three tests of whether the rising entanglement of the [field](../field/README.md) note explains the reading or reflects the geometry. The [apart](../apart/README.md) note ran the first, and the [sharp](../sharp/README.md) note the third. The outcomes were set out before this one was run. If the entanglement explains the reading, pairs of regions should agree on one reading in disturbed states as well as in the lowest. If it reflects the geometry, they should agree in the lowest state only. The result is neither as stated, and it is nearer the second. Agreement reaches beyond the lowest state, to every state that a relabelling makes from it. That is the covariance of the theory at work, and inside that family the pairs report the labelling of the state and not the diamond. Agreement does not reach generic states.

**Sources.**

- The field on the two rays, the circle it lives on, and the function $F$ that turns a cross ratio into the mutual information of the lowest state are those of the [field](../field/README.md) note. $F$ is the expression of Arias, Casini, Huerta and Pontello, [arXiv:1809.00026](https://arxiv.org/abs/1809.00026), checked there against a separate calculation.
- Relabelled states are those of the [apart](../apart/README.md) note. That a smooth relabelling of the circle acts on the lowest state by a unitary, and carries the algebra of a region to the algebra of its image, is standard and quoted. The apart note used it without recomputing it. Section B of [numerics.py](numerics.py) computes it here, from the two-point function of the relabelled state and with no use of the image.
- That every solution of Liouville's equation is locally of the form used below is Liouville's classical result. It is quoted from memory and was not checked against a source.
- Czech, Lamprou, McCandlish and Sully, [arXiv:1505.05515](https://arxiv.org/abs/1505.05515), describe "an auxiliary Lorentzian geometry whose metric is defined in terms of conditional mutual informations", which in their example is "two-dimensional de Sitter space". De Boer, Heller, Myers and Neiman, [arXiv:1509.00113](https://arxiv.org/abs/1509.00113), say that "perturbations in the entanglement entropy are solutions of a Klein-Gordon equation in an auxiliary de Sitter (dS) spacetime". Both were read as abstracts only. The last section says where the equations here resemble theirs. Nothing was compared with their papers.
- Connes and Rovelli, [arXiv:gr-qc/9406019](https://arxiv.org/abs/gr-qc/9406019), propose that the flow of time "is determined by the thermodynamical state of the system", through "the Tomita-Takesaki theorem". Read as an abstract only. That is another way to rebuild a time from a state, and it was not used here.

## What is given, and what counts as agreement

The matter on the two rays is one current on a circle. At reading $s$ the right ray is an arc of half angle $\sigma$ about one point, the left ray the same about the opposite point, with $\tan\sigma=e^{s}$. The two arcs between them are the wedges. Each ray is cut once, at the fractions 0.4 and 0.55, which gives six points and six arcs.

The rebuilding is given a state and the list of arcs. For two arcs with a gap on each side it has their mutual information $I$, and it turns that into an apparent cross ratio with the function of the lowest state,

$$\hat\eta=F^{-1}(I).$$

It is never given an angle. If the apparent cross ratios are those of some arrangement of the points, the pairs agree, and the arrangement is the shape the entanglement carries. Cross ratios of a real arrangement obey relations, and these are the tests.

| Statement | Lean ([Rebuild.lean](Rebuild.lean)) |
|---|---|
| Two regions and the two gaps between them: the cross ratios add to one. | `complement` |
| The order in which two regions are named does not matter. | `swap` |
| **Gluing.** For a region and two adjoining regions, what the cross ratio with their union leaves of one is the product of what the two parts leave. So $-\log(1-\eta)$ adds, as a measure on pairs of points would. | `left_over`, `glue`, `glue_log` |
| Three points and one cross ratio fix a fourth point. So $n$ points hold $n-3$ numbers once three are placed, and every further pair is a check. | `fourth_point` |
| A linear fractional map of the line changes no cross ratio, so three points can be placed anywhere. | `cr_lf` in [Field](../field/Field.lean) |

Six points give thirty pairs of arcs. Three of the thirty place the points and the other twenty-seven are checks. [check.py](check.py) does this in exact arithmetic for 100 random sets of six points: the twenty-seven come out as they were, a change of one hundredth to one of them is seen in that pair alone, and a change of one hundredth to one of the three spoils the nineteen others that use the point it moves.

## Three readings of one diamond

The same relations give three ways to read one diamond, each from different pairs.

$$s_{\text{rays}}=\tfrac12\log\frac{\hat\eta_{RL}}{1-\hat\eta_{RL}},\qquad s_{\text{wedges}}=\tfrac12\log\frac{1-\hat\eta_{W}}{\hat\eta_{W}},\qquad s_{\text{pieces}}=\tfrac12\log\Big(\frac{1}{\prod_{i,j}(1-\hat\eta_{ij})}-1\Big).$$

The third uses the four pairs made of one piece of each ray and does not need to know where the cuts are.

| Statement | Lean |
|---|---|
| The cross ratio of the two wedges is $\cos^2\sigma$, against $\sin^2\sigma$ for the two rays. | `wedges`, with `diamond_cr` in [Field](../field/Field.lean) |
| The rays give the reading, and so do the wedges. | `ray_reading`, `wedge_reading` |
| What the cross ratio of a piece of each ray leaves of one, in closed form. It multiplies when either ray is cut. | `piece_far`, `split_right`, `split_left` |
| **Four pieces.** With the rays cut at any two fractions, the four pairs of pieces leave $1/(1+e^{2s})$, which is what the two whole rays leave. | `four_pieces` |
| So the four pairs of pieces give the reading. | `pieces_reading` |

## What the states give

Mutual information in a disturbed state is the closed value of the lowest state plus a difference from a Gaussian calculation with 12 and with 18 smeared currents in each arc, extrapolated. Run on the lowest state by itself, with no use of the closed value, that calculation returns the three readings within 0.00025 of the true one. That is the error of the machinery.

At width $2L$ the reading of the diamond is $+0.1614$.

| State | From the rays | From the wedges | From the pieces | Spread |
|---|---|---|---|---|
| Lowest state | $+0.1614$ | $+0.1614$ | $+0.1614$ | 0 |
| Lowest state of a label stretched by 0.8 | $-0.0616$ | $-0.0617$ | $-0.0616$ | 0.0001 |
| Lowest state of a wiggled label | $+0.4212$ | $+0.4211$ | $+0.4212$ | below 0.0001 |
| Mode 1 warmed to 0.01 quanta | $+0.2052$ | $+0.1187$ | $+0.2001$ | 0.087 |
| Mode 1 warmed to 0.02 quanta | $+0.2469$ | $+0.0784$ | $+0.2377$ | 0.169 |
| Mode 1 warmed to 0.5 quanta | $+1.3269$ | $-0.8987$ | $+1.4457$ | 2.34 |
| Mode 2 squeezed by 0.05 | $-0.1450$ | $+0.5567$ | $-0.0229$ | 0.70 |
| Mode 2 squeezed by 0.5 | $+1.4340$ | $-1.1934$ | $+1.7603$ | 2.95 |
| Circle warmed to inverse temperature 2 | $+0.5290$ | $-0.2001$ | $+0.5870$ | 0.79 |

The first row holds by the way $F$ was taken and is there for comparison. The stretched label is $\tan\theta\to0.8\tan\theta$, and the wiggled one is the map of the apart note with its parameter at 1.2. A squeeze by 0.05 holds 0.0025 quanta on average, and a squeeze by 0.5 holds 0.27. At inverse temperature 2 the first mode holds 0.16 quanta.

The same table at widths $L$ and $4L$ has the same pattern ([numerics.py](numerics.py), section C). The two relabelled states spread by at most 0.0004. The others spread by 0.08 at a hundredth of a quantum and by 0.7 to 3.2 in the remaining rows. Doubling the hundredth of a quantum multiplies the spread by 1.95, so the disagreement is of first order in the disturbance.

The squeezed states are pure, so their failure is not a matter of the state being mixed. The warmed states are mixed, and nothing ties a pair of regions to the pair of gaps between them in a mixed state, so the wedges have an extra reason to disagree there. The pieces are compared with the rays by gluing alone, and they disagree in every disturbed row.

All thirty pairs of the six points, at width $2L$:

| State | Largest gap between a pair and the arrangement rebuilt from three pairs | Pairs within 0.002, of 27 |
|---|---|---|
| Lowest state, from the Gaussian calculation alone | 0.0004 | 27 |
| Lowest state of the stretched label | 0.00006 | 27 |
| Mode 1 warmed to 0.01 quanta | 0.033 | 2 |
| Mode 2 squeezed by 0.05 | 0.25 | 0 |

In the first row the arrangement rebuilt is the true one to 0.0002 in every cross ratio. In the second it is the image of the true one under the stretch, to 0.00007.

## The states that pass, and what they read

A relabelling $f$ of the circle carries the lowest state to another pure state. The state of any two arcs in the relabelled state is the lowest state's on the images of the arcs, so every pair gives the cross ratio of the images, and all of them fit one arrangement, the image of the true one. This is quoted. Section B of [numerics.py](numerics.py) computes the mutual information of six pairs directly from the two-point function of the relabelled state, for the two labels above, and finds the value of the image to 3 parts in 10,000 in the first and 3.5 in the second.

So in these states the pairs agree, and what they agree on is the reading of the image diamond.

- Under the stretch the image of the diamond at reading $s$ is the diamond at $s+\log0.8$, at every width. The rebuilt clock runs at the right rate and is set 0.223 back.
- Under the wiggle the rebuilt reading is ahead by 0.207, 0.260 and 0.326 at widths $L$, $2L$ and $4L$. The rebuilt clock runs at another rate.
- Adding a wave to any of these states changes nothing. A wave changes the mean of the current and not its fluctuations, and the mutual information of a Gaussian state depends on the fluctuations alone. This is written and not computed.
- A solution of the gain constraint, as the [sharp](../sharp/README.md) note places it in one spacetime, is at each reading a relabelled lowest state whose image is the diamond of one fixed reading $s_0$. Every pair then gives $s_0$ at every reading: the rebuilt clock stands still. This follows from that note and the paragraph above and was not computed.

The diamond and its dilaton do not enter any of this. The apart note found that the entanglement of the rays and the dilaton can be changed separately. This adds that when the entanglement is changed by a relabelling, every pair of regions changes together and consistently.

## The same demand between neighbouring points

For two short arcs the mutual information of the lowest state is $\eta^2/60$, and in a state with two-point kernel $k$ it is the same with $k$ in place of the lowest state's kernel:

$$I\approx\frac{(k(x,y)\,\ell\,\ell')^2}{60},\qquad k(x,y)=-4\pi\,\partial_x\partial_y\,G(x,y).$$

This is computed and not proved. For arcs of half length 0.02 at three separations, with 0.1 quanta in the first mode, the ratio of the two mutual informations is the squared ratio of the kernels to 5 parts in 10,000 (section E). Since $-\log(1-\eta)$ adds under gluing, an arrangement is a measure on pairs of points, and for short arcs the density of that measure is $|k|$. The sign is lost because the mutual information does not see it. So the pairs can agree only if $|k|$ is the kernel of an arrangement.

| Statement | Lean |
|---|---|
| The kernel of the lowest state in a label $f$ of a line is $f'(x)f'(y)/(f(x)-f(y))^2$. The slope of its logarithm in one point. | `ker`, `liouville_first` |
| **Liouville's equation.** The mixed second derivative of $\log k$ is $-2k$, for every label. | `liouville` |
| With $S=\tfrac1{12}\log\big((f(x)-f(y))^2/(f'(x)f'(y))\big)$ the kernel is $e^{-12S}$. That $S$ is the entropy of the interval between the two points, up to a constant, is the standard formula and is quoted. So this is an equation for that entropy. | `entropy_kernel` |
| For a kernel $g(x-y)$ the equation leaves over $-(\log g)''+2g$. | `defect`, `log_second`, `separation_slope` |
| The kernels $a^2/\sin^2(at)$ leave nothing over, for every $a$. The lowest state of the circle is $a=\tfrac12$. | `uniform_family`, `vacuum_kernel` |
| On a line, $a^2/\sinh^2(at)$ leaves nothing over, and it is the kernel of the label $e^{2ax}$. A warm state of an infinite line is a relabelled lowest state. | `uniform_line`, `warm_line` |
| With $N$ quanta in the first mode of the circle the kernel is $1/(2(1-\cos t))-2N\cos t$. Its first two derivatives, and their values at the opposite point. | `warm`, `warm_slope`, `warm_second`, `warm_opposite` |
| **At the opposite point the equation is missed by $16N(1+2N)/(1+8N)$,** which is not zero for any $N>0$ and is zero at $N=0$. | `warm_defect`, `warm_fails`, `lowest_passes` |

[check.py](check.py) evaluates what the equation leaves over in exact arithmetic. It is zero for three labels of a line and for the circle at 180 points. To first order in the quanta $N$ of the first mode it is $8N(\cos 2t-\cos t)$ at every separation $t$ tried. For a squeezed mode it is not zero at any of 79 points. In floating point (section F):

| State | Left over at separation $\pi/3$ | $2\pi/3$ | $\pi$ |
|---|---|---|---|
| Lowest state, and the two relabelled states | below $10^{-9}$ | below $10^{-9}$ | below $10^{-9}$ |
| Mode 1 warmed to 0.01 quanta | $-0.081$ | $+0.005$ | $+0.151$ |
| Mode 1 warmed to 0.5 quanta | $-7.00$ | $+2.52$ | $+3.20$ |
| Mode 2 squeezed by 0.5 | $+0.43$ | $-0.21$ | $+4.83$ |
| Circle warmed to inverse temperature 2 | $-1.38$ | $+0.77$ | $+0.98$ |

Three things follow, each written and not proved here.

- **The choice of $F$ cannot rescue the disturbed states.** Any other way of turning mutual information into a cross ratio must agree with $\eta^2/60$ for short arcs, where every state of this kind looks like the lowest. So it leads to the same demand on $k$.
- **Among kernels that depend on the separation only, the lowest state is alone on the circle.** The solutions are $a^2/\sin^2(at)$ and its hyperbolic twin. On the circle only $a=\tfrac12$ has the right period with one singular point. A warm state of the circle is therefore out, while a warm state of an infinite line is in, as the lowest state of an exponential label.
- **Which states pass.** Every relabelled lowest state passes, with or without a wave added. If Liouville's classical result is granted, a state of this Gaussian kind that passes has the kernel of some label, and is then a relabelled lowest state with a wave added. I have not checked the conditions that turn the local statement into one about the whole circle.

Liouville's equation says that the pairs of points, with $k\,dx\,dy$ as a metric, form a space of constant curvature. To first order about the lowest state a change $u$ of $\log k$ obeys $\partial_x\partial_y u+2k_0u=0$, a wave equation with a fixed mass on that space. These have the form of the statements quoted from the two abstracts in the sources. The quantities differ: theirs are entropies of single regions, and $k$ here governs the mutual information of two short arcs. In the lowest state and its relabellings the two are tied by `entropy_kernel`. In other states I did not relate them.

## What this does and does not show

- **Shown for the states computed.** In the lowest state and in two relabelled lowest states, at three widths, every pair tried fits one arrangement to within the error of the calculation. In six disturbed states the three readings differ by 300 to 13,000 times that error.
- **What the agreement reports.** In a relabelled state the pairs agree on the image of the diamond and not on the diamond. The image has the cross ratios of the true arrangement for every set of points only when the label is one of the maps that change no cross ratio, and those maps leave the lowest state as it is. So the true arrangement is rebuilt only in the lowest state, with or without a wave.
- **Bearing on the question.** The entanglement of pairs of regions does not carry a reading in a generic state, while the diamond has one in every state. Where the entanglement does carry a reading, it follows the labelling of the state, as the covariance of the theory requires. This does not support the claim that the rising entanglement explains the reading. Of the two outcomes set out beforehand it is the second, with "the lowest state" read as "the lowest state of some labelling".
- **Proved in Lean.** The relations of cross ratios, the three readings, Liouville's equation for the kernel of any label, and the amount by which quanta in the first mode miss it at one point. No field, state of a field or entropy is defined in Lean.
- **Computed and not proved.** Every statement about the mutual information of a state, including the law for short arcs.
- **Quoted and not proved.** That a relabelling acts by a unitary that carries regions to their images, and that Liouville's equation has no other local solutions.
- **One function was taken from the lowest state.** The rebuilding uses the lowest state's $F$. The written argument above says no other choice helps. A rebuilding that uses a different quantity, such as the negativity or the modular flow of a region, was not tried.
- **Gaussian states only**, with quanta in one mode or a thermal weight on twelve, on a circle. States that are not Gaussian were not considered.
- **Accuracy.** Mutual information is good to about 5 parts in 10,000, by comparison with the closed expression in the lowest state and with the image in the relabelled states. The disturbed rows have no independent check of that kind beyond the short-arc comparison of section E.
- **No backreaction.** The diamond is held fixed while the state of the matter is changed. How the dilaton answers the energy of these states is the subject of the apart note and is not repeated here.

## Files

| File | Contents |
|---|---|
| [Rebuild.lean](Rebuild.lean) | 29 audited declarations. Imports [Field](../field/Field.lean). |
| [check.py](check.py) | Exact rational checks: the relations, rebuilding six points from three cross ratios, the three readings, and what Liouville's equation leaves over. |
| [numerics.py](numerics.py) | Floating-point tables: sections A to F as cited above. Loads [../field/numerics.py](../field/numerics.py). |
