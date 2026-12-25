# Does a long-lived signal qualify as a permanent record?

**On a single analytic branch, a fixed sharp bit cannot newly acquire an exactly stable value on any open band.** This applies even with unknown old correlations and with extra memory degrees of freedom. The [original ring](../../jt-memory/shell/README.md) illustrates the distinction. Its ideal mode is informative across the horizon, yet two sharp readouts on opposite edges of that band would disagree about **2.94%** of the time. An asymptotic limit and any specified nonzero error tolerance require separate analysis.

## 1. A test with no clock or blank register

Use a common Hilbert space of solutions. At geometric section $s$, pull back a fixed binary material report to a projection $P_s$ on that space. Allow an arbitrary joint state $\rho$. For two sections define
$$
D_\rho(s,t)=\operatorname{Tr}\rho(P_s-P_t)^2 .
$$
This is a mathematical consistency test. For ideal projection readouts it is also the probability of getting different answers, including readout backreaction. Indeed
$$
P_s(1-P_t)P_s+(1-P_s)P_t(1-P_s)=(P_s-P_t)^2 .
$$
The result is symmetric under exchanging the labels. We do not postulate a sequence of interventions. If the two reports already commute, this is ordinary disagreement in a joint probability distribution. For incompatible reports a nonzero value need not mean that an unobserved classical bit spontaneously flipped.

Zero disagreement is equivalent to $(P_s-P_t)\sqrt\rho=0$ by the squared Hilbert–Schmidt norm. No full-rank assumption is necessary. Cauchy–Schwarz gives
$$
|p_\rho(s)-p_\rho(t)|^2\le D_\rho(s,t),\qquad
p_\rho(s)=\operatorname{Tr}(\rho P_s).
$$

**Rigidity on the support.** Take one connected interval of regular geometric labels. Suppose $t\mapsto D_\rho(s,t)$ is real analytic there for fixed $s$. This follows, for example, for finite matrices with analytic entries. If the bit perfectly repeats the answer at $s$ on a set of distinct points accumulating at an interior point, the analytic identity theorem gives zero disagreement everywhere on the interval. The same argument applies separately to the two candidate states, even if their supports differ. If both initially give the same statistics at a reference section, a new advantage is impossible for a perfectly repeating report. Here “initially” only labels where the source law is specified. No probability value or preparation is imposed there.

This is stronger than ruling out a transfer that must work on every possible input. It suffices that the proposed permanence holds on the two actual inputs. An effect can retain exactly the same mean while its individual answers fail to repeat, so testing only the mean is weaker.

**Classical compatibility alone.** Let $P_s$ commute with all the nearby reports. For commuting projections $A=P_s-P_t$ satisfies $A^3=A$, so either $A=0$ or $\|A\|\ge1$. Norm continuity forces local equality. Analyticity then gives equality on the entire branch, independent of any state. This also applies to a fixed sharp material register whose possible reports can all be read together in a classical description. Commutation at isolated sections is insufficient.

These results do not require postulating an analytic evolution in time. In the prior ring the label $u=1/r$ is inverse dilaton. In the band in question $W(j,u)>0$ uniformly on compact action ranges. The integrand $1/\sqrt{W}$ has a locally convergent power series in $u$ uniformly over the action interval by the binomial expansion around each positive value. Integration over action and an antiderivative in $u$ preserve real analyticity, as do exponentiation and the finite matrix products in the logical code. The exterior horizon is a regular point of this description. The argument does not continue a solution through a branch singularity. Analyticity for enlarged models must be checked afresh.

## 2. A finite obstruction for the original ring

Use the earlier fixed masses and parity source. At inverse radii $s=2.25$ and $t=2.75$ the two marker blocks accrue relative phase differences $\delta_0,\delta_1$ in the old memory modes. The two candidate states assign probability $1/2$ to each marker block. Under the sharp, ideal memory sign their equal disagreement probability is
$$
D_*=\tfrac12\left[\sin^2(\delta_0/2)+\sin^2(\delta_1/2)\right].
$$
In each block the projector difference is half the difference of two equatorial Pauli signs. Its square is the squared half-chord times the identity. This accounts for arbitrary within-block memory correlations.

For the high-action block, $l=0.0595995$, $h=0.0596005$ and
$$
\delta_1=\frac{1}{h-l}\int_l^h dj\int_s^t
\frac{du}{\sqrt{0.144^2/(4j^2)-1+0.088u^2+j^2u^4/4}} .
$$
The denominator squared is in $[0.91,1.2]$, so $0.45\le\delta_1\le0.525$. A sine remainder bound gives **$D_*>0.024$** even discarding the low block. [Band.lean](Band.lean) checks these integral inequalities. [check.py](check.py) independently encloses both blocks using 1,024 rectangles, rational arithmetic, outward square roots, and alternating sine bounds through degrees three and five. It gives $0.029369\le D_*\le0.029380$.

### Any fixed memory-only readout on the code

Write its compressed sign as $aI+eX_M+bZ_M+dY_M$ in the old memory convention. Put $r_\perp^2=b^2+d^2$. The longitudinal part is unchanged, while the transverse part has its squared chord multiplied by $r_\perp^2$. If this is a compression of sharp reports $\widehat P_s,\widehat P_t$ onto a **common** solution subspace $\Pi$ supporting the state, the actual disagreement is at least $r_\perp^2D_*$. With $Z=\widehat P_s-\widehat P_t$ the omitted term is positive,
$$
\Pi Z^2\Pi=(\Pi Z\Pi)^2+\Pi Z(1-\Pi)Z\Pi .
$$
In particular the angle alignment sign has $r_\perp=2/\pi$. Every such sharp extension gives over **1.17%** disagreement by the rational enclosure, or over 0.97% by the coarser Lean bounds. A compressed effect alone has no unique repeatability law. These claims do not apply to arbitrary instruments that rewrite the observer between readouts.

For this parity source the signed excess over chance at any report section is
$$
A=\tfrac3{40}[b(\cos x-\cos y)+d(\sin x-\sin y)]
$$
up to the transverse axis convention, where $x,y$ are the two phases relative to the source. The chord is at most two. Thus $A^2\le(3/20)^2r_\perp^2$ and
$$
\boxed{D_\rho(s,t)\ \ge\ (16/15) A^2}
$$
with strict inequality for any informative sign. The tighter enclosure yields a coefficient of $0.029369/(3/20)^2>1.305$. Each inequality concerns the same fixed display throughout the band. New couplings can change the transport law.

## 3. Recurrence, and where the no-go stops

There is a separate obstruction even to approximate uniform permanence if there is a repeatable geometric return with the same finite-dimensional unitary holonomy $g$. Let $F$ be any continuous scalar statistic on the compact unitary group. Every bound $F(g^n)\le b$ holding for all integers $n\ge N$ holds for **all** $n\ge0$. Choose a convergent subsequence $g^{k_i}$. Then $g^{k_{i+N}-k_i}$ tends to identity with exponent at least $N$. Multiplication by $g^m$ recovers every orbit value as a limit in the tail. Apply also to $-F$. A permanent positive advantage gap is impossible if it was absent at the reference return. The integer counts windings of a return, not elapsed duration. An infalling ring does not automatically supply such a return.

The analytic result has no universal finite-precision extension. For example, an analytic angle $\theta(x)=\pi x^2/(1+x^2)$ reaches neither a constant tail nor a discontinuity, but its deviation from $\pi$ for $|x|\ge R$ is bounded by $\pi/(1+R^2)$. For a rotated qubit this makes every pairwise disagreement in that region at most $\pi^2/[4(1+R^2)^2]$. This example separates notions of stability without claiming a JT derivation. A genuine nonanalytic material threshold, a disconnected sector, or nonanalytic propagation in an infinite apparatus can also evade a premise. Merely writing down a profile that vanishes identically outside a chosen band would assume a switching law. It needs its own physical derivation.

[Rigid.lean](Rigid.lean) verifies disagreement, the norm gap, both analytic arguments and the compact-group recurrence theorem using the local Mathlib analytic identity principle. [Transverse.lean](Transverse.lean) checks compression and the quantitative reductions. The probability interpretation, physical branch identification and finite-dimensional Pauli representation are written arguments.
