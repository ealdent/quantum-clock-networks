# Forward motion can slow down on the field lattice

The [classical orbit](GowdyCrossVolume.md) is convex in log area. Does positivity of the lattice energy suffice for its quantum mean to be convex as well? Lean supplies a counterexample for the cyclic centered differences used here.

## Same preparation, arbitrary launch area

[`rotor_packet`](GowdyVolumeAccel.lean) applies for $N\ge2$, $m\ge3$, both field steps positive and $\hbar>0$. Give it **any** nonempty open interval of signed momenta, for instance one entirely positive. It constructs a normalized product preparation $x=f\otimes u$ supported within the corresponding closed interval, with $u$ in the cyclically invariant two-field space.

Write $g_a(b)$ for the expectation of mean log volume at log area $b$ after preparing $x$ at $a$. It is a genuine finite first moment throughout the evolution. For each $a$,

* $g_a'(b)\ge3/4$ at every $b$.
* $g_a''(a)<0$ and $g_a$ is strictly concave in an open neighborhood of $a$.
* At all sufficiently close $b\ne a$, the joint state is no longer a product of scale and radiation.

The **same** preparation works at every launch. This does not say that one orbit stays concave. Neither the neighborhood nor the slowdown is uniform in the regulator.

## The term controlling the sign

At fixed nonzero $k$ the generator is $P+C(b)/k-3k/4$. The [velocity derivative](GowdyVolumeAccelBase.lean) along its wave evolution has numerator
$$
 C'(b)+i[P,C(b)]
$$
and denominator $k^2$. The scalar drift drops out. Differentiation under the momentum integral and identification with the [clock first moment](GowdyVolumeAccelClock.lean) use a prepared packet away from $k=0$. The [lattice construction](GowdyVolumeAccelPulse.lean) finds a single unit wave with negative expectation of the numerator at every $b$. Keeping only the explicit derivative of $C$ would miss the effect.

There is also a quantitative link to loss of product structure. For the prepared packets in [`slowdown_rate`](GowdyVolumeAccelEntangle.lean), let $z(k)=f(k)/k$ and $v$ be the initial rate of distance from the product set. With $\perp$ denoting projection off the corresponding unit factor,
$$
 0<v,\qquad \|z_\perp\|(-g_a''(a))
 \le 2\|z\|^2\|(P(a)u)_\perp\|v .
$$

These results concern this lattice quantization. They do not show that slowing persists in a field limit, or distinguish a physical quantum correction from a finite-difference effect. They do give a concrete test for regulators meant to recover the classical convexity law.
