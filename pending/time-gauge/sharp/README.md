# Does the gain constraint make the entanglement of the two rays rise?

Part of [Which part of a quantum clock fixes the history?](../README.md) · 25 December 2026 · AI-assisted mathematics and verification · Unreviewed

**No. A solution of the constraint holds the entanglement of the two rays fixed at every reading, and the corrections the quantum field adds to the constraint are numbers that cannot change that.** Such solutions exist for the field. Each is one picture enlarged: the solution that agrees with the lowest state of the strip at one reading is, at any other, the lowest state of a strip whose curvature radius has grown in step with the diamond. Placed in one spacetime it is an excited state with no energy on the rays and a least energy outside them, 5.0 units at width $6L$ for a solution built at $4L$. The rise found in the field note needs something the constraint does not contain, an exchange between the rays and the field beside them. On any finite set of modes of the two rays, no rule on the rays alone produces it, even one that makes the rays interact. So in this model the rising entanglement comes from placing every diamond in one spacetime in one state. The constraint does not produce it.

The [field](../field/README.md) note ended in a fork. A solution of the gain constraint holds the entanglement of the two rays fixed, and the lowest state of one spacetime makes it rise. The [apart](../apart/README.md) note took the second branch and stayed inside one spacetime. This note takes the first. It keeps the constraint, assumes no spacetime, and asks three things: whether the quantum field's own corrections change what the constraint does, whether a solution exists for the field at all, and what the rise would need.

**Sources.**

- The constraint, the reading and the three rules for what stays the same are those of the [JT](../jt/README.md) note and the review it cites. That the gain is the momentum of the reading when matter is described at fixed fractions is the review's identity. It is an input here and was not rederived.
- The field on the two rays, its kernel, the mutual information and the negativity are those of the [field](../field/README.md) note and its sources. Relabelled states and their energy are those of the [apart](../apart/README.md) note.
- That a smooth map of the circle acts on the lowest state of the current by a unitary, and changes the stress by the square of its slope plus a number proportional to its Schwarzian, is standard and quoted. The map of least energy below has a jump in its second derivative. Del Vecchio, Iovieno and Tanimoto, [arXiv:1811.04501](https://arxiv.org/abs/1811.04501), say in their abstract that the action extends to maps of Sobolev class $H^s$ with $s>2$, which would include it. Read as an abstract only. Nothing below depends on it, because smooth maps come as close to the least energy as one likes.
- The continuum note of the earlier autonomy study of this project found that a stretch of the current on one side of the tip alone is not implemented there by a unitary. It is cited for the contrast in the third section.

## What the constraint says about the matter

The reading is $s=\log(u_*/L)$. With matter described at fixed fractions $q=u/u_*$ of each ray the constraint is

$$G=g,\qquad G=i\hbar\,\partial_s ,$$

and it contains no matter operator. Its solutions are $\Psi(s)=e^{-igs/\hbar}\,\psi$ for one matter vector $\psi$. The matter is in the same state at every reading, and so is everything about its two rays.

The other descriptions of the JT note differ from this one by frames that relabel each ray by itself. At fixed affine distance the constraint is $i\hbar\,\partial_s+K$ with $K$ the sum of a boost of each ray. A statement about the two rays that survives all of these must survive any step that acts on each ray separately.

| Statement | Lean ([Sharp.lean](Sharp.lean)) |
|---|---|
| Take two rays and a third system in any joint state, pure or not. A step that acts on the third system by a unitary changes the state of the pair of rays by its own action on the pair and by nothing else. | `rid_local`, `lid_local` |
| **If the step acts on each of the three separately, four spectra stay where they were: that of the joint state of the rays, that of its partial transpose, and that of each ray.** | `flat` |
| Such steps compose to such a step. So the statement holds for any number of them, and for a rule that changes from reading to reading. | `steps` |

The mutual information is a function of the first, third and fourth spectra, and the negativity of the second. [check.py](check.py) repeats this on six random states of systems of dimensions 2, 2 and 3 in exact arithmetic. It extends `spectrum_local` of the [parts](../parts/README.md) note, which was for a pure state of two parts, and `ptr_spectrum` of the field note, which had no third system.

So under the constraint, in every description that relabels the rays separately, the entanglement of the two rays does not change with the reading.

## The corrections from the quantum field

For a quantum field a change of labels on a ray does more than rescale the stress. It adds a number proportional to the Schwarzian of the change (`split_value` in [Apart](../apart/Apart.lean)). The matter term that a frame moves into the constraint is the stress integrated against the frame's velocity, so the correction to the constraint is a number at each reading.

| Change of labels | What it adds | Where |
|---|---|---|
| Between any two of the three rules of the JT note. Each is linear fractional in the fraction: a stretch about the tip, and the map that multiplies $q/(1-q)$ by $1+e^{2s}$. | Nothing. The Schwarzian of a linear fractional map is zero. | `sch_lf` in [Apart](../apart/Apart.lean) |
| From the source paper's label $v$ of a point, at fraction $\sinh(av)/\sinh a$ with $a=w/2L$. | $a^2-\tfrac32a^2\tanh^2(av)$, which is not zero. It depends on the reading and the place, and on nothing in the matter. | `label_deriv`, `label_number` |
| The trace of the stress in a curved background, and the stress the lowest state itself carries. | Numbers fixed by the geometry, the same in every state. The trace shifts the dilaton by a constant, which cancels in the gain $C_R+C_L-2\Phi_0$. The rest adds a function of the reading. | Written |

A number added to the constraint at each reading turns $i\hbar\,\partial_s$ into $i\hbar\,\partial_s+f(s)$. The solutions change by a phase that depends on the reading, and $\psi$ is the same vector at every reading as before. So the result of the first section stands with these corrections included.

This covers corrections that are numbers. It does not cover a correction to the dilaton's equation that is itself an operator on the matter, which this model does not have, or the fluctuation of the stress.

## Do such solutions exist for the field?

At fixed fractions any matter vector gives a solution, so there are solutions as soon as the field on two rays has states. The question with content is whether one of them can be found among the states of the field in a spacetime. Take the solution that agrees with the lowest state of the strip at a reading $s_0$.

**As one picture enlarged.** In the lowest state of a strip of radius $L$ the currents at fractions $q$ and $q'$ of the two rays, for rays of affine length $bL$ with $b=e^{s}$, have the kernel

$$\frac{b^2}{(1+b^2\,qq')^2}.$$

| Statement | Lean |
|---|---|
| That kernel, from the kernel $L^2/(L^2+uu')^2$ at affine distances. | `fraction_kernel` |
| It is a different function of the fractions at every reading. So the lowest state of one strip is not a solution at two readings. | `vacuum_moves` |
| **In a strip of radius $L\,b/b_0$ the same rays have the kernel of the reading $\log b_0$.** | `magnified` |

So the solution through the lowest state at $s_0$ is, at the reading $s$, the lowest state of a strip whose radius has grown by the factor the diamond grew by. The diamond, the walls and the field are one drawing at a larger scale. Nothing in the matter marks one reading off from another, which is the statement of the [order](../order/README.md) note that with a sharp gain no rule orders the readings by the matter.

**As a state of one spacetime.** The matter on the two rays is one current on a circle. The right ray is the arc $(-\sigma,\sigma)$ and the left ray the arc opposite, with $\tan\sigma=e^{s}$. A solution needs a map $H$ of the circle that carries the two arcs at $s$ to the two arcs at $s_0$ and keeps fractions. The state is then the lowest state relabelled by $H$, as in the apart note.

| Statement | Lean |
|---|---|
| On one ray the map that keeps fractions multiplies the affine distance from the tip by $k=\tan\sigma/\tan\sigma_0$. It is linear fractional in $\tan(\theta/2)$. | `keep_fraction`, `keep_deriv` |
| Its slope is $k$ at the tip and $\sin2\sigma/\sin2\sigma_0$ at the corner. The product of the two is $\sin^2\sigma/\sin^2\sigma_0$. | `tip_slope`, `corner_slope`, `slopes_product` |
| No single linear fractional map carries the four ends of the rays at one reading to the four at another, unless the readings agree. | `no_common_symmetry` |

The symmetries of the lowest state are the linear fractional maps. So each ray is carried by a symmetry and the pair is not. The two maps have to be joined across the two wedges, the arcs of the circle between the corner of one ray and the tip of the other. Any smooth increasing join will do. What it does in the wedges is invisible on the rays.

[numerics.py](numerics.py) builds such a map at seven widths and compares kernels at 25 pairs of fractions. The relabelled state has the kernel of $s_0$ between the rays, and $1/(q-q')^2$ within each ray, to a few parts in $10^{14}$. That the relabelling is a unitary carrying each arc's observables to the image arc's is quoted.

The earlier continuum note found an obstruction to stretching the current on one side of the tip alone. It does not arise here. That stretch stops dead at the tip. This map runs smoothly through the tip and the corner into the wedges.

## What a solution costs in one spacetime

The energy of a relabelled state above the lowest state has density $e_H=\tfrac1{12}\bigl(\tfrac12-\tfrac12H'^2-\{H,\theta\}\bigr)$ (`excess_eq` in Apart). On the rays $\tan(H/2)$ is a linear fractional function of $\tan(\theta/2)$, so the density is zero there. All the energy is in the wedges and at the four ends of the rays, and it depends on the join.

**The least energy.** Write $\ell=\pi-2\sigma$ for the width of a wedge. Integrating by parts, the total energy is $\tfrac1{24}\oint\bigl[1-H'^2+(H''/H')^2\bigr]$. With $H$ and $H'$ fixed at both ends of a wedge, the join that makes this least has $\tan(H/2)$ a linear fractional function of $\tan(\nu\theta)$, where

$$\frac{\sin\nu\ell}{\nu}=2\sin\sigma\,\cot\sigma_0 .$$

When the right side exceeds $\ell$ there is no such $\nu$ and the hyperbolic functions take over, with $\nu^2$ replaced by $-\kappa^2$. The energy is then

$$E_{\min}=\frac1{12}\Bigl[\,\ell\,(1-4\nu^2)-8\nu\cot\nu\ell+2\tan\sigma+2\tan^2\!\sigma_0\cot\sigma\,\Bigr].$$

It is made of a constant density $(1-4\nu^2)/24$ in each wedge, a weight $(\tan\sigma-2\nu\cot\nu\ell)/12$ at each corner and a weight $(\tan^2\!\sigma_0\cot\sigma-2\nu\cot\nu\ell)/12$ at each tip. The weights sit at points because the second derivative of this join jumps at the ends of the rays.

| Statement | Lean |
|---|---|
| For a map of constant Schwarzian $2\nu^2$ the two-point combination $g'(x)g'(y)/(g(x)-g(y))^2$ is $\nu^2/\sin^2\nu(x-y)$. With the end values and slopes of the last table it gives the condition on $\nu$. | `const_kernel`, `matching` |
| The combination $g''/g'-2g'/(g-h)$ is $-2\nu\cot\nu(x-y)$, and a linear fractional map applied afterwards does not change it. | `const_connection`, `connection_lf` |
| The jumps of $H''/H'$ at a corner and at a tip are $2\nu\cot\nu\ell-\tan\sigma$ and $2\nu\cot\nu\ell-\cot\sigma\tan^2\!\sigma_0$. | `corner_piece`, `tip_piece`, `corner_trig`, `tip_trig` |
| The formula is the two wedges and the four jumps. | `cost_parts` |
| At $\sigma=\sigma_0$ the condition gives $\nu=\tfrac12$ and the energy is zero. | `matching_zero`, `cost_zero` |

That this join is the least is a written argument. In a wedge the integral is $\int\psi'^2$ plus terms fixed by the ends, with $\psi=\log$ of the slope of $\tan(H/2)$, to be made least with $\psi$ given at both ends and $\int e^{\psi}$ given. A least value is attained, any join that attains it has constant Schwarzian, and among joins of constant Schwarzian the condition above picks exactly one. The script adds 32 other joins at each of three widths. Every one costs more, by an amount that grows as the square of the change.

For the solution built at width $4L$, where $s_0=1.288$:

| Width | Reading $s$ | Branch | $\nu$ or $\kappa$ | Density in a wedge | Two wedges | Two corners | Two tips | $E_{\min}$ |
|---|---|---|---|---|---|---|---|---|
| $L$ | $-0.652$ | $\nu$ | 1.287 | $-0.235$ | $-1.023$ | $+1.323$ | $+5.443$ | 5.743 |
| $2L$ | $0.161$ | $\nu$ | 1.675 | $-0.426$ | $-1.201$ | $+0.760$ | $+2.430$ | 1.989 |
| $3L$ | $0.756$ | $\nu$ | 1.976 | $-0.609$ | $-1.070$ | $+0.464$ | $+1.139$ | 0.533 |
| $4L$ | $1.288$ | $\nu$ | 0.5 | 0 | 0 | 0 | 0 | 0 |
| $5L$ | $1.800$ | $\kappa$ | 5.591 | $+5.251$ | $+3.440$ | $-0.953$ | $-1.599$ | 0.888 |
| $6L$ | $2.304$ | $\kappa$ | 13.61 | $+30.92$ | $+12.303$ | $-2.908$ | $-4.358$ | 5.037 |
| $8L$ | $3.307$ | $\kappa$ | 56.37 | $+529.7$ | $+77.602$ | $-14.252$ | $-18.720$ | 44.630 |

Energies are conjugate to the global time of the strip, in which light crosses from wall to wall in time $\pi$. One quantum of the lowest mode of the current has energy 1. The closed formula agrees with direct integration of $\tfrac1{24}\oint[1-H'^2+(H''/H')^2]$ to eight digits, the density in the wedges agrees with a direct subtraction of the two kernels, and on the rays that subtraction gives less than $2\times10^{-9}$.

The energy is zero at the reading where the solution was built and positive everywhere else. Seen from one spacetime, a solution of the constraint is the lowest state at one reading only. At every other reading the field beside the rays is excited by the amount needed to hold the rays as they were.

**A cheaper way that is not quite a solution.** The relabelling $\tan F=e^{s_0-s}\tan\theta$ of the apart note is smooth and carries the rays at $s$ to the rays at $s_0$. It keeps the entanglement of the rays fixed at every reading. It does not keep matter at fixed fractions, so it solves the constraint only in other labels on each ray.

| Statement | Lean |
|---|---|
| A primitive of the square of its slope. Over a full turn it grows by $\pi(\lambda^2+1)/\lambda$ with $\lambda=e^{s_0-s}$. | `dilation_primitive` |
| So its energy is $\tfrac\pi8(\lambda+1/\lambda-2)=\tfrac\pi2\sinh^2\tfrac{s-s_0}{2}$, which is positive unless the reading is unchanged. | `dilation_cost`, `dilation_cost_pos` |

That the energy is the integral of the primitive's rate over the circle is written, and the script confirms the value by integration. It is 2.00 at $L$, 0.55 at $2L$, 0.44 at $6L$ and 2.22 at $8L$, between about a third and a twentieth of $E_{\min}$.

## What the rise needs

Put the constraint's solution beside the lowest state of one spacetime.

| Width | Reading $s$ | One spacetime: mutual information | Negativity | The constraint: mutual information | Negativity |
|---|---|---|---|---|---|
| $L$ | $-0.652$ | 0.000932 | $5\times10^{-7}$ | 0.092846 | 0.035529 |
| $2L$ | $0.161$ | 0.011412 | 0.000871 | 0.092846 | 0.035529 |
| $4L$ | $1.288$ | 0.092846 | 0.035529 | 0.092846 | 0.035529 |
| $6L$ | $2.304$ | 0.247079 | 0.128276 | 0.092846 | 0.035529 |
| $8L$ | $3.307$ | 0.447094 | 0.258478 | 0.092846 | 0.035529 |

In one spacetime the state of each ray, at fixed fractions, is the same at every reading, because a change of scale is a symmetry of the lowest state on one ray. Only the joint state changes. The script takes 32 modes on each ray that are fixed functions of the fraction.

| Width | Entropy of one ray's modes | Entropy of both rays' modes | Mutual information of the modes | Closed value |
|---|---|---|---|---|
| $L$ | 2.036635 | 4.072339 | 0.000930 | 0.000932 |
| $2L$ | 2.036635 | 4.061881 | 0.011389 | 0.011412 |
| $4L$ | 2.036635 | 3.980767 | 0.092502 | 0.092846 |
| $6L$ | 2.036635 | 3.829104 | 0.244165 | 0.247079 |
| $8L$ | 2.036635 | 3.642432 | 0.430837 | 0.447094 |

The entropy of the pair falls by 0.43 nats while the entropy of each ray stays where it is. The sizes of the entropies depend on the number of modes. Their differences do not, to the accuracy the last two columns show.

| Statement | Lean |
|---|---|
| **A unitary rule on the pair of rays keeps the spectrum of their joint state, whatever interaction between the rays it contains and whatever a third system does by itself.** | `closed` |
| Two two-level rays with nothing known about them, and the same rays fully entangled, are in the same state ray by ray. | `same_rays` |
| Their joint states have different spectra. So no rule on the two rays carries one to the other. | `other_joint` |
| Exchanging the pair with a copy held in a third system brings the third system's state in. The exchange is of each ray with its own copy and has no term between the rays. | `exchange` |

So the history of those modes in one spacetime is the history of no rule on the two rays, with or without an interaction between them. A falling entropy of the pair, with each member unchanged, needs a third system that the rays exchange with. This is a statement about a finite set of modes, and the limits below say what becomes of it for the whole field. [check.py](check.py) works the smallest case on six two-level systems. Each ray is entangled with a partner outside, and two more systems outside are entangled with each other. Each ray is exchanged with one of those two. The rays' joint spectrum goes from four values of $\tfrac14$ to $1,0,0,0$, their mutual information from 0 to 2 bits, and each ray alone is half the identity before, between and after.

In one spacetime the third system is the field in the two wedges. A mode at a given fraction of a ray at a later reading covers ground that at an earlier reading lay in a wedge. As the diamond grows each ray takes in a piece of each wedge, and correlations that the lowest state holds between the two ends of a wedge become correlations between the two rays. This is the nesting of the apart and field notes seen from the rays, and the six systems above are its smallest case.

The constraint has no such system. Its matter lives on the two rays, its matter terms act on one ray at a time, and its solutions hold everything about the pair fixed.

## What this says about the question

The question was whether the rising entanglement explains the time the clock reads or reflects the geometry it was computed from. The test proposed was to drop the spacetime, keep the constraint with the quantum field in it, and see whether the constraint forces the rise.

- **It does not.** The constraint holds the entanglement of the rays fixed, and its quantum corrections are phases.
- **Its solutions are real states of the field.** They are not excluded by the field theory. Each is the same picture at every reading, and in one spacetime each costs energy at every reading but one.
- **The rise is put in by the embedding.** It needs all the diamonds to sit in one spacetime, in one state, with the field between the rays and the walls as a third party. Those are assumptions about geometry. The apart note found that the size of the rise depends on the state and only its direction does not, which is the nesting.

So on the evidence of this model the entanglement of the rays reflects the geometry. It records how one diamond sits inside the next. It does not generate the reading, and the theory's own timeless rule is satisfied with no change in it at all.

Two things remain on the other side. Among relabelled states the entropy of an interval fixes the source of the dilaton (apart note), so entanglement and the gravitational field carry the same information there. And a constraint with a third party in it, such as one that kept the field beyond the rays, could in principle force a rise. The JT constraint on the data of the two rays is not of that kind.

## What this does and does not show

- **The constraint is an input.** That the gain is $i\hbar\,\partial_s$ at fixed fractions is the review's identity, a classical derivation under the assumptions stated there. A different constraint would need its own analysis.
- **Corrections that are numbers.** The Schwarzian term and the trace are numbers and give phases. The fluctuation of the stress is not treated. The continuum note found that the gain has a divergent variance in the lowest state, and nothing here repairs that.
- **Finite systems in Lean, the field by quotation.** `flat` and `closed` are theorems about matrices of any finite size. For the field, that a relabelling acts by a unitary carrying each arc's observables to the image arc's is quoted, and with it the statement that the entanglement of the rays is the lowest state's at the image.
- **No spectrum for the full field.** The joint state of two regions of a quantum field has no density matrix, so `closed` says nothing about the full field. It applies to any finite set of modes, and the table is one such set. It does not extend. A theorem of Connes and Størmer (J. Funct. Anal. 28, 1978), quoted from memory and not reread, says that in an algebra of the kind the two rays carry, a unitary of the algebra brings any state as close as one likes to any other. Such a unitary is an interaction between the rays of no physical form, and the constraint contains no interaction between them at all. What does extend to the full field is the statement for rules without interaction, through the mutual information and the negativity.
- **Relabelled states only.** The least energy is over lowest states relabelled by a map of the circle that keeps fractions exactly. Other states with the same two rays, if there are any, are not considered, and no lower bound over all states is claimed.
- **The least energy is a written argument** for its being least. Lean has the identities the formula is built from and its value at the unchanged reading. The script has the formula against direct integration and against 96 other joins.
- **The join of least energy is not smooth.** Its second derivative jumps at the four ends, which is why part of the energy sits at points. Smooth joins come as close as one likes. That the action by unitaries covers the least join itself rests on an abstract.
- **One starting state.** The tables are for the solution through the lowest state at $4L$. The formulas hold for any $s_0$. Solutions through other states were not built.
- **The negativity** is extrapolated from 48 and 64 modes on each ray, as in the field note.
- **The second of the three tests** set out earlier, rebuilding the reading from many pairs of regions with no shape given, is the [next note](../rebuild/README.md). The pairs agree only in relabelled lowest states, and there they report the labelling of the state. For a solution of the constraint placed in one spacetime as above, that makes every pair give the reading $s_0$ at which it was built.

## Files

| File | Contents |
|---|---|
| [Sharp.lean](Sharp.lean) | Two rays and a third system under steps that act separately, a rule on the rays alone, the exchange and its two-level example, the number a change of labels adds, the map that keeps fractions and its slopes, the kernel at fixed fractions and its enlargement, and the identities behind the two energies. Forty-two audited declarations. |
| [check.py](check.py) | Exact arithmetic: six random states of three systems under three kinds of step, the exchange on six two-level systems, the map that keeps fractions and the two kernels at four pairs of readings, and nine cases of the energy identities. |
| [numerics.py](numerics.py) | Floating point: the kernels of the relabelled state, its energy by the closed formula, by integration and by subtraction of kernels, 96 other joins, the second family, and the three tables. |
