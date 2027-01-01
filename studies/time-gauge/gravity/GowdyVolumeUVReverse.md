# Volume can run backward after phase renormalization

Work in the [polarized radiation sector](GowdyVolumeUVSum.md) with [signed momentum superpositions](GowdyVolumeUVFlow.md). A forward crossing clock requires the probability below threshold $c$ to be nonincreasing with $b$ for every state. This necessary condition fails, even with a fixed detector and only vacuum preparations for the radiation.

## Quantifiers

Let $U(a,b)$ be any family of unitaries on the signed scale space such that
$$
 [U(a,b)x](k)=L_b(k)\overline{L_a(k)}\,T(k;a,b)x(k),
 \qquad |L_t(k)|=1\quad\text{almost everywhere}.
$$
$T$ denotes the corrected radiation tower. This includes every finite drift $r(b)$ through $L_b(k)=e^{ikr(b)}$, and allows nonlinear momentum dependence. No time derivative or continuity of $L$ is assumed. A separate null set is allowed for each identity and each input.

Choose **any** momentum interval $[l,u]$ of positive length, **any** time window $[A,B)$ of positive length, any fixed real volume threshold $c$, and any finite $v\ge0$. [`Realizes.reversal`](GowdyVolumeUVReverse.lean) constructs $A\le a<b<B$ and a normalized scalar packet $g$ supported in that interval with

$$
 M_{U(a,b)(g\otimes\Omega)}(c) >
 M_{g\otimes\Omega}(c)+ v(b-a),
 \qquad M_x(c)=\Pr_x(G\le c).
$$

One can insist on strictly positive momentum throughout. The packet and the two slices can depend on the phase prescription and on all four tests. The stronger [mesh theorem](GowdyVolumeUVReverseBand.lean) gives a witness on every sufficiently fine equal subdivision of each sufficiently short window of length $1/D$ starting at $A$.

This is a statement about **probability per unit log area**. It does not assert infinite velocity of a single geometry. Even $v=0$ rules out increasing crossings for all states. The use of a vacuum preparation at $a$ is legitimate for a composable unitary evolution. Its inverse transports that input to any chosen initial slice.

## Why endpoint phases cannot repair the law

1. [Shift the time origin](GowdyVolumeUVReverseStart.lean) to $A$. Translating the oscillator equation rescales $k$ to $k/e^A$ in the vacuum overlap. The short-time estimate is still uniform on the original band.
2. Take $n$ steps of length $1/m$, with $m=Dn$. For the proof only, after each step project onto the vacuum line at every $k$. In the volume representation the [projection commutes with the detector](GowdyVolumeUVZenoLeft.lean), so projecting cannot increase the unnormalized detected mass.
3. For each step the vacuum multiplier differs by at most $C/m$ from the endpoint phase times $\exp(-ik\delta(a,b)h_m)$. This uses the **infinite** mode tower. Both factors telescope. By [contractivity](GowdyVolumeUVZeno.lean) the accumulated amplitude error is at most $C/D$. The phase $L_{A+1/D}\overline{L_A}$ gives a single normalized envelope [independent of $n$](GowdyVolumeUVReverseEndpoint.lean), even if it varies irregularly inside the window.
4. The remaining displacement is $-\delta(A,A+1/D)h_{Dn}$. At fixed $D$ this tends to minus infinity. [The detector estimate](GowdyVolumeUVDetector.lean) bounds the shortfall in the final projected mass by $2C/D$ plus a term tending to zero. Start with a packet translated sufficiently far right that less than half its mass is below $c$. Translation preserves its momentum support. Choose $D$ with $(v+2C)/D<1/2$, then let $n$ grow.
5. If no step gained more than $v/m$, the accumulated mass gain could be at most $v/D$. The [single-step extraction](GowdyVolumeUVGain.lean) normalizes a nonzero input at which this bound fails. It is again a product with the vacuum. **The witness itself uses just one unprojected unitary step**.

The fixed threshold test is weaker than comparing two full clock histories. Its failure is enough to exclude any increasing random path or increasing operator family with these marginal distributions on all preparations. It leaves restricted preparations, alternative observables, different quantum dynamics and other gravitational sectors open.
