# How entangled is the scalar field across a cut of the JT diamond?

24 December 2026 · Research notes · Unreviewed, with Lean checks

**In the vacuum of the strip the answer is always one known function of a cross ratio, and the reading of the clock is itself a cross ratio.** Three things follow. Across a single cut of one ray there is nothing to compute: a symmetry of the vacuum carries any cut to any other, and the answer is set by the width of the cutoff in the parameter of that symmetry. With a buffer between the two sides the mutual information is finite. It is constant for cuts at fixed affine fractions, rises to a ceiling for cuts placed by a proper distance, and falls to nothing for cuts at the source paper's labels. The two rays of the diamond need no cut and no cutoff. Their mutual information is a strictly increasing function of the reading, from $(u_*/L)^4/60$ for a small diamond to about a third of the reading for a large one. A solution with a sharp dilaton gain holds that number fixed, so it cannot be the vacuum of one spacetime at two readings.

Part of [Which part of a quantum clock fixes the history?](../README.md) It continues the note on [cuts](../cut/README.md), which left this calculation open. No priority is claimed.

**Sources.**

- The geometry is section 2 of Chandrasekaran, [arXiv:2611.34924](https://arxiv.org/abs/2611.34924), version 1, read through an automated page reader. Its section 2.2 takes "a pure Gaussian state" of canonical pairs with centres and widths left free. It gives no mode functions and no two-point function. So the paper does not fix the state used here.
- The mutual information of two intervals for a chiral current is from Arias, Casini, Huerta and Pontello, [arXiv:1809.00026](https://arxiv.org/abs/1809.00026). Their final formula and its limits reached me through a reader that summarized the later sections and did not quote them. I therefore checked the formula against a separate calculation ([numerics.py](numerics.py)).
- The coefficient at small cross ratio, of which $\eta^2/60$ is the case of a field of dimension one, belongs to the literature on two intervals. I believe it is due to Calabrese, Cardy and Tonni, [arXiv:1011.5482](https://arxiv.org/abs/1011.5482). I confirmed the identifier by search and did not reread the paper.

## The state, and why everything is a cross ratio

Take the massless scalar on the strip $ds^2=L^2\sec^2\sigma\,(-d\tau^2+d\sigma^2)$ with reflecting walls at $\sigma=\pm\pi/2$, in its lowest state. This is an assumption added to the paper. With $\xi$ the embedding invariant of the [cuts](../cut/README.md) note, the two-point function for walls that hold the field at zero is $-\frac{1}{4\pi}\log\frac{\xi-1}{\xi+1}$. That is the standard result of the method of images and is not formalized. The matter on a light ray is the current $J=\partial_u\phi$ along it.

| Statement | Lean |
|---|---|
| $\xi-1$ and $\xi+1$ are $\cos\Delta\tau-\cos(\sigma_1-\sigma_2)$ and $\cos\Delta\tau+\cos(\sigma_1+\sigma_2)$ over $\cos\sigma_1\cos\sigma_2$. Each numerator is a product of two functions of one light-cone coordinate, so the two-point function is a sum of such functions. The last step is written. | `xi_sub_one`, `xi_add_one` |
| The current that moves one way lives on a circle of circumference $2\pi$. In the coordinate $z=\tan$ of half the angle, its two-point function is $dz\,dz'/(z-z')^2$. | `circle_kernel` |
| That form is kept by every linear fractional map, and so is every cross ratio. | `kernel_lf`, `lf_deriv`, `cr_lf`, `cr_affine` |
| Between a point of the right ray at affine distance $u$ and a point of the left ray at $u'$, $\xi=1+2uu'/L^2$. | `xi_rays` |
| The correlation of the two currents is then $L^2/(L^2+uu')^2$, up to the constant in front. | `propagator_arg`, `mixed_first`, `mixed_second` |
| This is the vacuum kernel between $u$ and the point $-L^2/u'$ of the same line. | `image_kernel` |

The affine distance $u$ is a linear fractional function of $z$ (checked in [check.py](check.py)). So the whole content of the matter on the two rays is one current on one line, in its vacuum:

- the right ray is the interval $(0,u_*)$;
- the left ray is the interval $(-\infty,-L^2/u_*)$;
- the two gaps between them are the wedges between the corners and the walls.

The walls turn the wave that moves one way into the wave that moves the other, which is why the two rays share a line. In flat space they carry independent fields.

For two intervals of that line the mutual information depends only on their cross ratio $\eta$, a number between 0 and 1. From the source,

$$I(\eta)=-\tfrac16\log(1-\eta)+U(\eta),\qquad U(\eta)=\pi\int_0^\infty \frac{s\,\theta(s,\eta)}{\sinh^2\pi s}\,ds ,$$

with $\theta$ the phase of ${}_2F_1(1+is,-is;1;\eta)$. For small $\eta$ it is $\eta^2/60+\eta^3/70$. Near 1 it is $-\tfrac16\log(1-\eta)-\tfrac12\log\bigl(-\log(1-\eta)\bigr)$ plus a slowly varying remainder. It increases with $\eta$, because mutual information cannot fall when a region grows. That last step is a written argument.

**The check.** [numerics.py](numerics.py) takes $N$ smeared currents in each of two intervals, with test functions built from Chebyshev polynomials. Their commutators are the rationals $1/(n^2-m^2)$ (exact, in [check.py](check.py)). Their covariance within an interval is diagonal, and between intervals it is a smooth integral. The mutual information of these finitely many modes is a lower bound on the true value. It uses nothing from the source except the commutator and the two-point function.

| $\eta$ | Formula | $N=4$ | $N=12$ | $N=20$ | Extrapolated |
|---|---|---|---|---|---|
| 0.01 | $1.6811\times10^{-6}$ | $1.4511\times10^{-6}$ | $1.6533\times10^{-6}$ | $1.6708\times10^{-6}$ | $1.6808\times10^{-6}$ |
| 0.1 | $1.8238\times10^{-4}$ | $1.5780\times10^{-4}$ | $1.7937\times10^{-4}$ | $1.8127\times10^{-4}$ | $1.8235\times10^{-4}$ |
| 0.5 | $7.4031\times10^{-3}$ | $6.4200\times10^{-3}$ | $7.2681\times10^{-3}$ | $7.3523\times10^{-3}$ | $7.4009\times10^{-3}$ |
| 0.9 | $7.1843\times10^{-2}$ | $6.0349\times10^{-2}$ | $6.9453\times10^{-2}$ | $7.0873\times10^{-2}$ | $7.1730\times10^{-2}$ |

Every finite $N$ lies below the formula and rises toward it. With the error taken to fall as $1/N^2$, the extrapolated values agree with the formula to a few parts in a thousand. The formula was evaluated two ways, by its series in $\eta$ and by its expansion in $1-\eta$, which agree to twelve digits where both converge. Above $\eta=0.9$ the formula was not checked independently.

## One ray: a single cut has no invariant

| Statement | Lean |
|---|---|
| The affine fraction of a cut is its cross ratio with the tip, the corner and the far end of the line, and it is unchanged by a change of scale and origin. | `fraction_cr`, `share_affine` |
| The flow that multiplies the odds $q/(1-q)$ by a constant keeps the tip and the corner in place and carries any interior cut to any other. | `mob_odds`, `one_cut` |
| For the tip side $(0,p)$ and the corner side $(q,1)$, with a gap between them, the cross ratio is the ratio of the odds of $p$ and $q$. In the parameter $t=\log$ odds it is $e^{-\Delta t}$, with $\Delta t$ the width of the gap. | `buffer`, `buffer_exp` |
| The flow leaves that cross ratio alone. | `buffer_flow` |

The flow is linear fractional, so it is a symmetry of the vacuum on the ray. It is the flow with weight $q(1-q)$ that the [review](../../jt-clock-review/README.md) identified as the one selected by the vacuum on a fixed interval. Three points, the tip, the cut and the corner, have no cross ratio. So the entanglement between the tip side and the corner side is the same at every position of the cut. It is infinite, and with a cutoff that respects the symmetry it is the same number everywhere.

With a buffer the answer is finite and exact:

$$I(\text{tip side}:\text{corner side})=I\bigl(e^{-\Delta t}\bigr),\qquad \Delta t=\log\frac{\text{odds}(q)}{\text{odds}(p)} .$$

For a narrow buffer this is $\tfrac16\log(1/\Delta t)-\tfrac12\log\log(1/\Delta t)$ plus a remainder. To first order $\Delta t$ is the width of the buffer divided by $q(1-q)$.

So the question "how does the entanglement across a moving cut change with the reading" has no answer for the field until a rule places the buffer. Its answer is then the buffer's width in $t$ and nothing else. The second hand of the cuts note, for the field in its vacuum, reads the cutoff.

## One ray: what each rule for the buffer gives

**Cuts placed by the metric are a ruler.** Along a ray, $\xi$ with any fixed point of the strip is a constant plus a constant times the affine distance (`ruler`). So cuts at fixed distances from one point sit at affine distances that are an affine function of fixed numbers, whatever the point is and however it moves with the reading. Four such cuts have the same cross ratio at every reading (`ruler_cr`). The paper's labels $v=2\lambda/w$ are a ratio of two distances and are not a ruler: the cross ratio of the labels $0,\tfrac13,\tfrac23,1$ is $1/4$ only in the flat limit, lies above it for a narrow diamond and below it for a wide one (`label_cr`, `label_gap`, `label_above`, `label_below`).

| Buffer edges at | Cross ratio of the two sides | Mutual information as the reading grows |
|---|---|---|
| Fixed affine fractions, or fixed fractions from the opposite tip | constant (`buffer_flow`) | constant |
| Fixed proper distances from the line through the tips | $\frac{p}{q}\cdot\frac{b-q}{b-p}$ with $b=e^{s}$; below $p/q$ and rising (`fixed_cr`, `fixed_below`, `fixed_mono`) | rises to a ceiling |
| Fixed distances from the far corner, or fixed proper times before the future tip | a similar form in $e^{2s}$ | rises to a ceiling |
| The paper's labels $v_-<v_+$ | odds ratio of $\sinh(v_\pm a)/\sinh a$ (`label_odds`); tends to $e^{-(v_+-v_-)a}$ | a small rise, then a fall to zero like $e^{-(v_+-v_-)\,w/L}/60$ |

The rise in the middle rows comes only from the corner, which is the outer end of the corner side and moves away. The exact values are in [check.py](check.py). In nats, from [numerics.py](numerics.py):

| Reading $s$ | $-1.24$ | $-0.50$ | $0.34$ | $1.58$ | $3.88$ | $8.46$ | $17.61$ |
|---|---|---|---|---|---|---|---|
| Affine fractions 0.45 and 0.55 | 0.0182 | 0.0182 | 0.0182 | 0.0182 | 0.0182 | 0.0182 | 0.0182 |
| The paper's labels 1/3 and 2/3 | 0.00134 | 0.00138 | 0.00147 | 0.00139 | 0.00057 | $3.5\times10^{-5}$ | $8.4\times10^{-8}$ |
| Distances from the centre line | 0.0239 | 0.0260 | 0.0271 | 0.0277 | 0.0279 | 0.0279 | 0.0279 |
| Distances from the far corner | 0.00716 | 0.00735 | 0.00739 | 0.00740 | 0.00740 | 0.00740 | 0.00740 |

Of the cuts the theory supplies, only the paper's labels give a history on one ray that keeps changing. The others either do nothing or stop.

## Two rays: the reading is a cross ratio

| Statement | Lean |
|---|---|
| The piece $(u_1,u_2)$ of the right ray and the piece $(u'_1,u'_2)$ of the left ray have cross ratio $\dfrac{(u_2-u_1)(u'_2-u'_1)}{(L^2+u_1u'_1)(L^2+u_2u'_2)}\,L^2$. | `two_ray_cr` |
| For the two whole rays it is $\eta=\sin^2\sigma_S=e^{2s}/(1+e^{2s})$. | `diamond_cr`, `sin_half` |
| Its odds are $e^{2s}$. The reading is half the logarithm of the odds of the cross ratio. | `eta_odds`, `eta_range` |
| In the proper width, $\eta=\tanh^2(w/2L)$. | `eta_width`, `odds_tanh` |
| $1/(1-\eta)=1+e^{2s}$, the multiplier of the rule that pairs the two tips in the [JT note](../jt/README.md). | `eta_multiplier` |
| $\eta$ increases strictly with the reading, so any strictly increasing function of it takes each value at one reading only. | `eta_strictMono`, `recover` |
| The leading part of the mutual information is $\tfrac16\log(1+e^{2s})$. It lies between $s/3$ and $s/3+e^{-2s}/6$, and grows at the rate $\eta/3$. | `leading`, `eta_rate` |
| The tip side of a cut on the right ray, taken with the whole left ray, has odds $(u/L)(u_*/L)$. | `piece_odds` |

So the mutual information between the matter on the right ray and the matter on the left ray is $I(\eta(s))$. It is finite. It needs no cut inside a ray and no cutoff, because the two rays are separated on the line by the two wedges.

| Width $w/L$ | Reading $s$ | $\eta$ | Mutual information (nats) | $\tfrac16\log(1+e^{2s})$ |
|---|---|---|---|---|
| 0.5 | $-1.376$ | 0.0600 | 0.000063 | 0.0103 |
| 1 | $-0.652$ | 0.2136 | 0.00093 | 0.0400 |
| 2 | 0.161 | 0.5800 | 0.0114 | 0.1446 |
| 4 | 1.288 | 0.9293 | 0.0928 | 0.4417 |
| 8 | 3.307 | 0.99866 | 0.447 | 1.102 |
| 16 | 7.307 | $1-4.5\times10^{-7}$ | 1.450 | 2.436 |
| 24 | 11.307 | $1-1.5\times10^{-10}$ | 2.587 | 3.769 |
| 40 | 19.307 | $1-1.7\times10^{-17}$ | 5.003 | 6.436 |

For a small diamond it is $(u_*/L)^4/60$, which is $w^4/960L^4$. For a large one it grows by $1/3$ for each unit of the reading, less a correction that falls off only as the logarithm. Between $w=24L$ and $40L$ the growth is $0.151$ for each unit of $w/L$, against the limit $1/6$. In flat space it is zero.

The same formula covers a part of the diamond. By the cuts note, $(u/L)(u_*/L)=\sinh^2(d/2L)$ with $d$ the distance from the cut to the far corner. So the tip side of a cut and the whole opposite ray have $\eta=\tanh^2(d/2L)$. A cut kept at a fixed distance from the far corner keeps that number fixed.

The rate of the leading part, $\eta/3$, is one sixth of the rate $r(s)=2e^{2s}/(1+e^{2s})$ of the third rule in the JT note. That rule is the vacuum's own flow on a ray, run by an amount $\log(1+e^{2s})$.

## What this does to the clock proposal

The [parts](../parts/README.md) note showed that frames acting on two parts separately cannot change the entanglement between them. The three rules of the JT note relabel each ray by itself. So the mutual information of the two rays at each reading is the same number in every one of those descriptions. It is a history that none of them removes.

**A sharp gain holds it fixed.** With the gain sharp, matter is still at fixed fractions on both rays, by the review's identity. Every property of the state of the two rays is then the same at every reading, and so is this one.

**The vacuum of one spacetime does not.** Within each ray the vacuum looks the same in fractions at every reading, because a change of scale is linear fractional. Between the rays the correlation at fractions $q$ and $q'$ is $e^{2s}/(1+e^{2s}qq')^2$ up to the constant in front, which depends on the reading. The mutual information is $I(\eta(s))$ and increases strictly.

So no solution with a sharp gain is the vacuum of the strip at two different readings. A solution that agrees with it at one reading carries, at every other reading, the correlations of a diamond of the wrong size.

**Why.** Moving from one reading to the next at fixed affine distance stretches both rays away from the tip. On the line that carries both rays this is a stretch by $e^{s}$ on one side of the tip and by $e^{-s}$ on the other. The symmetry of the vacuum is the stretch of the whole line by one factor. That is the boost about the tip, and it lengthens one ray while it shortens the other. In flat space the two rays carry independent fields, each stretch is a symmetry by itself, and nothing changes. In the strip the walls tie the rays together.

**It is a quantum effect.** With no matter and a constant dilaton, the classical configuration has zero gain at every reading and is trivially still. The vacuum is not. The difference has no small parameter except the size of the diamond: it is a pure number, about 0.01 nats at $w=2L$ and 1.45 nats at $w=16L$.

**Two ways to read it.** Either the gain constraint is kept, and its solutions are not the vacuum of one spacetime at more than one reading. Or the vacuum of one spacetime is kept, and then the matter alone tells the reading, by a quantity that no ray-by-ray change of description alters. In the table of the cuts note the vacuum is still at fixed affine distance, the third row, with the corner moving outward. That it is the right state is a physical input the minimal theory does not supply.

## What this does and does not show

- **The state is assumed.** The numbers are for the lowest state of the strip with reflecting walls. The paper's state is a pure Gaussian on the diamond with its widths left free. The vacuum restricted to the diamond is mixed, so the two are different states. With walls that let waves through, or with another state, the two-ray number is different. If the two rays carry independent fields, as in flat space, it is zero.
- **Mutual information is not entanglement alone.** For two regions that are not the whole system it counts every correlation, classical and quantum together. No measure of entanglement alone, such as the negativity, was computed. For the two sides of a buffer it is the usual finite stand-in for the entanglement across a cut.
- **The function is quoted.** The formula for $I(\eta)$ came through a summarizing reader. The direct calculation confirms it between $\eta=0.01$ and $0.9$ to within the accuracy shown. Its behaviour near 1, which gives the growth for wide diamonds, rests on the formula.
- **Which algebra.** The mutual information is that of the currents in the two regions. The paper has one constant mode shared by both rays. The source for $I(\eta)$ notes that for two intervals this theory has operators that belong to neither interval's currents. None of that is included.
- **Lean covers real-variable identities only.** No field, state or entropy is formalized. The link from the two-point function to the mutual information is the cited theory of Gaussian states.
- **Frames as unitaries.** Linear fractional maps act as unitaries that keep the vacuum, which is standard and quoted. The stretch of both rays away from the tip is not a product of unitaries of the two rays. The [continuum note](../../jt-autonomy/continuum/README.md) treats the related stretch of one side.
- **The dilaton is not treated.** The stress of the vacuum, its fluctuation and any correction to the dilaton equation are left out. The continuum note found that the gain has a divergent variance in this state.
- **The regulator.** The paper's cap at label $\varepsilon$ is set to zero.
- **Written only.** The two-point function of the strip, the identification of the vacuum flow, that $I$ increases with $\eta$, the limits of the label rule, and every statement about the clock proposal.

## Files

| File | Contents |
|---|---|
| [Field.lean](Field.lean) | Cross ratios and the maps that keep them, the buffer and the flow on one ray, the affine ruler and the paper's labels, the two rays on one line, and the reading as a cross ratio. Forty-three audited declarations. |
| [check.py](check.py) | Exact arithmetic: 1736 linear fractional maps, 72 ruler cases and 36 two-ray cases in the strip, the cross ratio of the rays at seven sizes, six buffer rules at seven widths, and the 196 commutators of the modes. |
| [numerics.py](numerics.py) | Floating point: the formula for $I(\eta)$ by two expansions, the direct Gaussian calculation with up to twenty modes in each interval, and the tables above. |
