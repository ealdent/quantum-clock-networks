# A finite information budget on an unbounded exterior

**Main result.** In a fixed-mass circular reduction of Jackiw–Teitelboim (JT) gravity, the length of the accessible internal state curve over an entire ordinary exterior passage is finite. Even a shell of unbounded proper length cannot use the mass coupling to run a clock with arbitrarily many distinguishable readings. With ordinary pressure and an unbounded end the optimal uniform bound on length is proportional to a difference of comparison black hole entropies. The same scale controls how many different conserved marker values can be converted into permanent reports. The statements concern the specified radial quantization and access to internal variables.

- [Spectrum.md](Spectrum.md) gives the exact optimized binary acquisition probability for a specified old reader spectrum.
- [Transfer.md](Transfer.md) isolates information acquired through gravity even with arbitrary local rotations. It derives the exact two-system strength and a universal upper bound on the number of scalar marker values recordable with fixed accuracy.
- [Record.md](Record.md) constructs an exact lossless binary recorder and an explicit many-value lower bound of the same order as the upper bound.
- [Clock.md](Clock.md) gives matching families of clock readings and audits the role of old correlations.
- [The abstract decoding results](../ticks/README.md) turn length into single-read success, accessible information, and an exact short-curve quantum information optimum.

## 1. What goes into the calculation

Set the anti-de Sitter radius to one. Use the [existing action and corner convention](../../jt-memory/shell/README.md), with a material ring separating two vacuum regions. The circular reduction is that of [Achúcarro and Ortiz, Eqs. 6–9](https://arxiv.org/pdf/hep-th/9304068#page=4). For the surface junction compare [Mann, Oh and Park, Eqs. 2.11–2.17](https://arxiv.org/pdf/0812.2297#page=6). Denote the exterior and interior mass parameters by $b=a^2$ and $m=c^2$, with $a>c\ge0$. Use
$$
\Delta=a^2-c^2,\quad B=(a^2+c^2)/2,\quad s=(a+c)/2,\quad t=(a-c)/2,\quad
\kappa=4G_3,\quad \epsilon=\kappa\hbar .
$$
The comparison vacuum of horizon radius $z$ has Bekenstein–Hawking entropy $S(z)=2\pi z/\epsilon$ in nats [in these conventions](https://arxiv.org/pdf/1204.6088#page=1). Write $\Delta S=S(a)-S(c)$. This is a combination of two fixed mass parameters. A vacuum horizon can be excised in the glued spacetime. We never assume an entropy increase of the actual solution.

On an ordinary, monotone timelike component with $r>a$, $r$ is the physical circle radius, or JT dilaton. Let $v$ be the magnitude of its derivative in invariant worldline length, $j=\kappa r M>0$ the scaled matter action for total rest energy $M$. Write $l,w$ for the positive normal derivatives. The unsquared equations imply
$$
 l^2=v^2+r^2-c^2,\qquad w^2=v^2+r^2-a^2,\qquad
 l-w=j/r,\quad l+w=\Delta r/j ,
$$
$$
 v^2=\left(\frac{\Delta^2}{4j^2}-1\right)r^2+B+\frac{j^2}{4r^2}.
$$
The matter term is $-j(r)\,d\sigma/(\kappa r)$ in the action, with $d\sigma$ invariant length. For fixed material variables the pressure divided by density is $1-rj'/j$. The operator version of the dominant energy inequality used below is $0\le r j'(r)\le 2j(r)$ on the retained sector. It is stronger than a restriction on the mean stress of one particular state. Only the lower derivative bound enters the upper estimates.

As in the earlier calculation, use the difference of boost angles in the canonical momentum, remove the common geometry-only phase, solve the radial constraint on one branch, then quantize. The generator in radius, up to an overall sign, is $p_r(j(r))/\epsilon$ by spectral calculus, with
$$
 p_r(j)=\log\frac{l+v}{w+v},\qquad
 \partial_j p_r(j)=\frac{1}{rv}=\frac{1}{r^2\sqrt{W(j,1/r)}},
\qquad W(j,u)=\frac{\Delta^2}{4j^2}-1+Bu^2+j^2u^4/4.
$$
For example, differentiating $l-w=j/r$ at fixed radius gives $dv/dj=-lw/(jv)$, and the log ratio has velocity derivative $1/l-1/w$. The zero-action limit of $p_r$ is zero. Positive spectra must be on the allowed common branch. We take finite internal dimension, without a common upper bound on that dimension. The mass operator may fail to commute at different radii. It includes all reader resources driving the evolution. An added velocity-dependent one-form is a different model, treated [separately](../connection/README.md).

Evaluate the same internal measurement at different sections by the unitary identification on solutions. No instrument is supplied with $r$, a changing decoder, or the answer. Purify any old state for the bound. Subtracting a scalar equal to the midpoint of the generator spectrum leaves norm equal to half the diameter. The projective speed, the square root of its variance, is no larger. Thus the lifted state has length
$$
 L[R,T]\le \frac{1}{2\epsilon}\int_R^T \operatorname{diam} p_r(j(r))\,dr .
$$
This follows by integrating the norm of the component of the derivative orthogonal to the ray. The lift requires no physical clean ancilla. Mixed states, preexisting records and correlations with inert spectators are allowed. The hypothesis of unitary transport on a common internal space matters. Adding a separate accessible gravitational record of momentum or using a section-dependent observable can violate the inference bound.

## 2. No speed cutoff, no pressure condition

Since $l\ge w>v\ge0$,
$$
0\le p_r(j)\le X(r)=\tfrac12\log\frac{r^2-c^2}{r^2-a^2}.
$$
Square the ratio, cross multiply and use $2v(l-w)\ge0$. This remains uniform right up to zero velocity, even though the action derivative diverges there. Define
$$
 F_z(r)=\tfrac12[(r+z)\log(r+z)+(r-z)\log(r-z)],\quad
 C(r)=F_a(r)-F_c(r).
$$
Then $-C'=X$ and $0\le C(r)\le (a-c)a/(r-a)$. Hence
$$
 2\epsilon L[R,T]\le C(R)-C(T),\qquad C(R)=\frac{\Delta}{2R}+O(R^{-3}).
$$
The expansion follows by expanding $X$ at infinity and integrating. The logarithmic singularity of $X$ at $a$ is integrable. With $0\log0=0$ and $h(q)=-q\log q-(1-q)\log(1-q)$,
$$
\boxed{L[a,\infty)\le\frac{C(a)}{2\epsilon}
=\frac{S(a)}{4\pi}h\!\left(\frac{a-c}{2a}\right).}
$$
Here and below a closed endpoint at a horizon denotes the exterior limit. On compact subintervals the unconstrained width is a supremum. One level can have arbitrarily small positive speed and another arbitrarily large speed by solving the jump for their positive actions. Balanced amplitudes then give half the integrated width in length. Such profiles need not respect ordinary pressure.

## 3. Sharp comparison-entropy bound under the pressure restriction

Suppose the same sector extends out to arbitrarily large $r$ with nondecreasing $j$ in operator order. Every eigenvalue obeys
$$
 j\le k(r)=r\big(\sqrt{r^2-c^2}-\sqrt{r^2-a^2}\big),\qquad k(\infty)=\Delta/2=:J.
$$
This follows since the jump decreases with $v$. Comparing any fixed section to arbitrarily large sections gives $j\le J$ everywhere. In particular $l+w\ge 2r$, $r(l-w)\le 2st$, $l-w\le 2t$, $v^2\ge s^2+t^2$. Thus $lw\ge r^2-t^2$ and $(l+v)(w+v)\ge(r+s)^2$. For $A\ge D>0$,
$\log(A/D)\le(A-D)/\sqrt{AD}$ by $x\le\sinh x$ at $x=\frac12\log(A/D)$. It follows that
$$
p_r(j)\le 2t\left(\frac1r-\frac1{r+s}\right),\qquad
\boxed{ L[R,\infty)\le\frac{a-c}{2\epsilon}\log(1+s/R)
\le\frac{\log2}{4\pi}\Delta S. }
$$

The exact supremum of lifted length at fixed $a,c,R$ is
$$
 L_*=\frac{1}{2\epsilon}\int_R^\infty p_r(J)\,dr .
$$
Indeed $p$ increases in $j$. Use two constant levels $J$ and $\eta\downarrow0$, and equal weights to approach the supremum. Both have pressure equal to density. A full-rank mixture with equal diagonal probabilities has the same variance on its unitary purification. Accessible distinguishability can be much smaller than this length.

The coefficient $\log 2$ is sharp uniformly for **length**. At $J$ one has $l,w=r\pm\Delta/(4r)$ and $v=\sqrt{B+\Delta^2/(16r^2)}$. Holding $a$ fixed and letting $c\uparrow a$ yields
$$
\frac{p_r(J)}{a-c}\longrightarrow\frac{a}{r(r+a)} .
$$
The pointwise bound divided by $a-c$ is bounded by this integrable limit. Integration from $a$ to infinity gives $\log2$ by dominated convergence. Taking a small but strictly positive lower level for each geometry suffices. No claim of this sharp coefficient for discrete decoding follows.

For instance $N$ exactly distinguishable material clock states require $(N-1)\pi/2\le L$, hence $N-1\le(\log 2)\Delta S/(2\pi^2)$. For equal prior odds and **any** fixed measurement,
$$
 NP_{\rm correct}\le 1+(N-1)\sin\min\{\pi/2,L/(N-1)\}\le1+L .
$$
The [full proof](../ticks/README.md) also gives $I\le L^2/2$ nats of directly readable information for any prior. Far out this is $O(R^{-2})$. A finite number of distinguishable readings does not by itself count physical interventions, events, or durable records. The following studies separate these questions.

## 4. Scope and checks

A complete monotone exterior end is needed for the stronger uniform action ceiling. A finite turning branch can exceed $J$. The [turning analysis](../stalls/README.md) excludes unlimited classical returns in this black hole case and examines the small-action-gap limit. We supply no quantum rule for continuing through a turning point. The direction of increasing radius never needs to be identified as the future. These results assume Lorentzian geometry and regular sections. They cannot derive a causal structure from a measurement.

[Geometry.lean](Geometry.lean) proves the width and pressure-regime inequalities and finite-interval integration. [Entropy.lean](Entropy.lean) proves the derivative and integral formula, positivity, tail bound and horizon entropy identity. The reduction, spectral transport, continuous limits and optimality are written proofs. The more general literature includes [Gyhm, Rosa and Šafránek on distances between unitarily related states](https://arxiv.org/abs/2308.16086) and [Górecki et al. on information and Fisher length](https://arxiv.org/abs/2403.10248). The specific restrictions to this model are essential. No priority claim is intended.
