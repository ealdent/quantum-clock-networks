# What a scalar subtraction changes at large clock momentum

The [fixed-scale test](GowdyVolumeChoice.md) assumes tight unscaled momentum. Here the carrier $s$ tends to infinity. The packet is supported in $[s,s+1]$ and can have arbitrary wave multiplicity.

## A uniform estimate and its converse

Let $V_T$ multiply a momentum wavefunction by $e^{-iT/k}$ and $W_d$ by $e^{ikd}$. Put $d=T/s^2$. For $s>0$, [the vector estimate](GowdyVolumeDriftPhase.lean) and [the CDF estimate](GowdyVolumeDriftMass.lean) give
$$
 \|V_T x-e^{-2iT/s} W_d x\|\le |d|\,\|x\|/s,\qquad
 |F_{V_T x}(c)-F_x(c-d)|\le 2|d|/s \quad (\|x\|\le1).
$$

So bounded shifts of the reading can result from action differences of order $s^2$. There can still be an overall phase. For unit packets with tight reference positions, agreement with any fixed shift $d_0$ at every threshold is [equivalent](GowdyVolumeDriftRecover.lean) to $T/s^2\to d_0$. For any tolerance in that identification a [finite set of tests](GowdyVolumeDriftRecover.lean) suffices eventually, even among unbounded actions. Escape to either infinity is equivalent to the scaled action tending to the same infinity.

## Application to the two-field wave Hamiltonian

For the maximal admissible subtraction let $\lambda_N(t)$ be the bottom of the physical spectrum of $C_N(t)$. Along a common subsequence for the [clock kernel](GowdyVolumeKernel.md), there is locally uniform convergence

$$
 \frac{\lambda_N(t)}{N^2}\to g(t),\qquad
 \frac{1}{N^2}\int_0^t \lambda_N(r)\,dr\to f(t)=\int_0^t g(r)\,dr .
$$

[The limit rate](GowdyVolumeFloor.lean) is strictly positive, nondecreasing and locally Lipschitz, with $g(b)\le e^{2(b-a)} g(a)$ for $a\le b$. This uses the two nonnegative parts of the energy, the mesh lower bound and the trial-state upper bound. In particular $f$ is strictly increasing, convex and continuously differentiable.

Write $F(t,c)$ for the limiting volume CDF before subtracting the spectral bottom. The [joint extraction](GowdyVolumeComparedJoint.lean) gives the actual subtracted limit

$$
 F_{\rm sub}(t,c)=F(t,c+f(t)).
$$

The convergence is uniform where either reading is bounded, with the other allowed to range over the full real line. Both the resulting volume law and its complementary area law are normalized. [The two limits differ](GowdyVolumeCompared.lean) at some volume threshold for every $t\ne0$. Since the new clock still moves at least as fast as the reference drift, for $a\le b$ we also have

$$
 F(b,c+3(b-a)/4+f(b)-f(a))\le F(a,c)
$$

for every $c$. No concentration estimate is needed. This quantifies a physical choice left open by the clock cone. Selecting the spectral bottom requires an additional prescription.
