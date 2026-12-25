# What the free scalar actually transmits

**An exact exchange exists between geometrically opposite ports. The free wave simply carries the signal across the diamond. It never writes it into a second, persistent material mode.** This distinction matters for the proposed 65% readout. There is a second obstruction when the two ports use their own affine rulers and the dilaton gain is required to remain sharp.

All results here concern one minimally coupled real massless scalar, smooth fixed-curvature Jackiw–Teitelboim (JT) diamonds without a reflecting wall in their interior, and the current algebra away from the endpoints. We work at zero tip regulator. No moving asymptotic boundary, additional detector coupling or fluctuating change of ruler is assumed. The sharp gain restriction is the [proposed additional reduction](../../jt-clock-review/README.md). It is not part of the bare assertion that JT has constant curvature.

## 1. Read the transfer directly from the field equation

Use [Chandrasekaran, equations (2.2)–(2.7) and (2.10)](https://arxiv.org/pdf/2611.34924#page=7). Variation of the dilaton fixes the metric curvature. The scalar is not multiplied by the dilaton in that action. In conformal coordinates its equation reduces to $\partial_x\partial_y\phi=0$. The scalar stress still sources the dilaton. The following claim is about scalar data at *metric*-anchored points. Anchoring on the dilaton itself can change the result.

Write $a=\sigma_S$, $D=2a$, $x=\tau+\sigma+a$, $y=\tau-\sigma+a$. The four sides of the diamond are the sides of $[0,D]^2$. The displayed coordinates distinguish two tips by convention. The relation works in either direction and introduces no apparatus switching schedule, travel duration or order of measurements. Every smooth solution is $\phi(x,y)=f(x)+g(y)$. Consequently

$$
\partial_x\phi(x,0)=\partial_x\phi(x,D),\qquad
\partial_y\phi(0,y)=\partial_y\phi(D,y).
$$

The same identities hold for the free field as distributions smeared away from the endpoints. The constant scalar mode drops out. Derivative data are equal on the following paired sides.

| Geometric port | Paired port | Variable held fixed |
|---|---|---|
| Lower right, $y=0$ | Upper left, $y=D$ | $x$ |
| Lower left, $x=0$ | Upper right, $x=D$ | $y$ |

At the algebraic level a current is $J(h)=\int h\,d\phi$ along a side. For the indicated orientation the symplectic form $\int h\,dk$ is preserved by carrying the smearing function along that same characteristic. The equalities extend to the exponentiated currents and bounded functions of the resulting canonical pairs. They follow from the equations for field data. There is no need to supply a separate exchange Hamiltonian.

## 2. Two definitions of the observer give different answers

**Port register.** Encode a marker on the lower right and a memory on the lower left. On each side one can use a nonzero smooth real function $h$ supported in an interior interval and the pair $J(h),J(qh)$ in an increasing parameter $q$. Their commutator is $i(\hbar/4)\int h^2dq$ in the cited convention. The two sides commute. In a regular representation, rescale each pair and use the usual oscillator Hilbert space up to multiplicity. The even/odd decomposition of oscillator number defines a bit. The operator interchanging $|2n\rangle$ and $|2n+1\rangle$ for each $n$ defines its Pauli $X$. Multiplicity and all unused modes may carry old information. The current equalities above transport the entire pair, so they transport these bit algebras as well.

Identify the left side as the memory port in both lower and upper descriptions, and use **matched** smearing functions. Right and left contents are exchanged automatically. In the two-bit model take
$$
\rho=\tfrac14(I+c Z_A+b X_A Z_M),\qquad c=b=3/5 .
$$
Both anticommuting terms square to the identity. Thus $\rho$ is strictly positive on the two-bit code, and $M$ alone is exactly $I/2$. Consider the alternatives $\rho$ and $(\rho+X_A\rho X_A)/2$. This is the [relative marker comparison](../../jt-observer/exchange/Relative.md) in the fractional frame, with no assumption that the free scalar supplies a discrete sinusoidal boost splitting. The field equation gives $Z_{\rm upper,left}=Z_A$. It has yes probabilities $4/5$ and $1/2$. The equal-prior decision score is $13/20$. The coding choice, marker projection hypothesis, access to a bounded bit observable and input correlations are explicit resources. Free propagation itself has supplied the routing. No new durable record or local oscillator apparatus is derived.

**Persistent material register.** Identify the same old memory by its transported characteristic data. It is now on the upper right. Its algebra is exactly the original $M$ algebra. Every observable there commutes with the marker projections. The trace pairing with either alternative therefore agrees for arbitrary preexisting correlations, even if no factorization of the full field is available. The lower-left contents have vacated the left port. Calling the upper-left mode the memory implicitly replaces the carrier. A fixed mode does not learn the answer. A joint observable at the crossing of two waves can see both waves without either transporting a disturbance into the other. This is the distinction between a direct measurement and an independent record.

The no-transfer statement applies to the free characteristic algebras. A decomposition into overlapping standing waves can give a nontrivial matrix representation of the same transport. A prescribed perfectly reflecting Dirichlet or Neumann wall likewise redirects one incident characteristic with a sign, wherever the method of images applies. Its sign and routing alone do not mix two independent incident signals into a stored result. More general interfaces, dilaton-dependent detector locations and boundary recoil require their own physics.

## 3. The two affine rulers do not automatically agree

The matched comparison uses the same characteristic label at both ends. It is inexpensive if the port is *defined by that label*. It is not what a detector with its own fixed affine profile at the opposite tip measures.

In the zero-regulator diamond put $b_*=u_*/L=\tan a$, $s=\log b_*$. On the lower-right side the fraction from its tip is $q=\tan(x/2)/b_*$. On the upper-left side its own affine fraction measured from the upper tip is $\tilde q=\tan(a-x/2)/b_*$. Choose the increasing orientation from corner to upper tip, $v=1-\tilde q$. The tangent subtraction identity gives

$$
v=T_\lambda(q)=\frac{\lambda q}{1-q+\lambda q},
\qquad \lambda=1+b_*^2,\qquad
\frac{v}{1-v}=\lambda\frac{q}{1-q}.
$$

This formula uses the same center-based normalization of the two tip frames, the time reflection of the metric used in the source paper. It applies as well to the reflected port pair. A receiver with fixed upper profile $h(v)$ on the upper left tests $J(h\circ T_\lambda)$ on the lower right. If one instead supplies the profile $h(T_\lambda^{-1}v)$, it always tests the same lower profile $h(q)$. Such geometric adaptation is exactly what needs explanation when the two local rulers are specified independently. Anchoring both ends by the common null characteristic is an alternative convention. It does not furnish an independently calibrated physical memory.

## 4. Strict blindness and a uniform obstruction

Write $o(z)=z/(1-z)$. Let the marker's dephasing operator be localized on the lower ray at $q\ge u>0$, away from both endpoints. Let the fixed upper receiver be localized at $v\le w<1$. Once
$$
(1+e^{2s})\,o(u)>o(w)
$$
the pullback of the receiver has support strictly disjoint from the marker. Locality of the current commutation relations gives **exactly identical statistics for every state**. This holds for all bounded effects generated by the respective intervals. Neither entropy nor a probability distribution of the memory appears in the proof.

In the fractional frame a pointwise upper effect pulled back as $E_s$ respects one sharp gain fiber on arbitrary inputs only when $E_s$ is constant almost everywhere. Indeed the gain sections are $e^{-igs/\hbar}\psi$ with $\psi$ independent of $s$. Applying $E_s$ must again have that form. Consequently the large-$s$ commutation just proved implies blindness for **every** size if the receiver is required to preserve the same fiber. The argument uses the unbounded size range of this sharp-sector construction. A cap requires separate treatment. The cutoff criterion itself still applies whenever the indicated sizes are allowed.

There is an exact robustness obstruction for a nontrivial compact upper projection $P$. Choose two sufficiently different scales so its pullbacks $P_1,P_2$ have disjoint support. For finite current pairs their independent regular canonical algebras admit a joint calibration answering yes on one and no on the other. Thus $\|P_1-P_2\|=1$. The same conclusion holds for any two separated algebras with the independent product-state property. For any fixed effect $C$ the larger of $\|P_1-C\|,\|P_2-C\|$ is at least $1/2$, and $C=I/2$ attains that uniform error. Hence a nontrivial compact projector of this kind cannot even be approximated **uniformly for all geometries and states** by a sharp-sector-compatible pointwise effect. This is stronger than failure of exact covariance, but says nothing against a small error for a particular packet.

For an individual geometry, if $E_*$ is any effect commuting with the dephasing projectors and $\|E_s-E_*\|\le\epsilon$, the excess score of $E_s$ is at most $\epsilon\|\rho-\mathcal D\rho\|_1/2$. In a binary pinching $\|\rho-\mathcal D\rho\|_1\le1$ by its equal-mixture representation. In particular one can use a disjoint pullback as $E_*$ to bound the required calibration change for a positive signal.

## 5. Can an extended current observable evade the obstruction?

A candidate is a profile spanning the *whole* ray and invariant under the changes of ruler. Under a specific representation assumption there is a stronger negative answer. Use the vacuum representation of the chiral free current restricted to an interval. The vacuum here specifies a representation, not the state or readiness of the detector. For the mathematical inputs see [Garbarz and Palau, §3.1, especially equations (29)–(35)](https://arxiv.org/pdf/2209.00035#page=7). We use Möbius covariance, the one-particle realization $L^2(\mathbb R_+,p\,dp)$, its bosonic Fock representation and the separating property of the vacuum on the interval algebra. We do **not** infer that a particular JT quantization with its boundary and zero modes has this representation globally.

The map $o$ takes the interval to the half-line and conjugates $T_\lambda$ to dilation by $\lambda$. Constancy of the pulled-back effect as $\lambda$ ranges over $(1,\infty)$ implies invariance under every dilation, since ratios fill $(0,\infty)$. Almost-everywhere constancy suffices by strong continuity. Even a nonempty open interval of sizes suffices in this group argument.

On the one-particle space, $t=\log p$ and the amplitude rescaling $F(t)=e^t\widehat f(e^t)$ convert dilations to translations of $t$. In any nonzero particle sector all $t_i$ translate together. There is no nonzero invariant square-integrable function, since constancy along their common center would give infinite norm. Equivalently successive disjoint translates of a fixed unit strip must have the same squared norm, so every strip has norm zero. Thus the vacuum is the only invariant direction. The same reasoning applies to two independent chiral factors under the simultaneous dilation.

If a bounded interval effect $E$ is invariant then $E\Omega$ is a multiple of the vacuum $\Omega$. Since the vacuum is separating, **$E$ is scalar**. This excludes trying to use a nontrivial bounded invariant constructed only from the receiver's current interval in this representation. Allowing the global dilation implementer itself, edge observables, or moving the test with the geometry changes the algebra. Formal integrals of stress called modular Hamiltonians require particular caution about this distinction.

## 6. A positive limit and a negative limit with the same gain distribution

The obstruction for a sharp sector is not uniform for sources merely having a narrow spread of gain. Let $h$ be a smooth normalized packet supported in $(-1,1)$. For $W>1$ take the two families
$$
\psi_{\pm,W}(s)=W^{-1/2}h((s\mp W^2)/W)\,e^{-igs/\hbar}.
$$
Tensor either packet with the same matter and memory density in fractional variables. The packets differ only by a log displacement and an irrelevant phase, so they have the same gain probability density at each $W$. Their gain second moment about $g$ is $\hbar^2\|h'\|^2/W^2$ and tends to zero. They are normalizable for every finite $W$ without taking an improper state as an input.

Keep the upper receiver fixed in its own $v$ coordinates. Choose it so that at $T_\lambda=I$ the direct yes probabilities are $4/5$ and $1/2$ of §2. In a Möbius-covariant normal representation, the pulled-back effect is strongly continuous at $\lambda=1$. For the minus family, $1+e^{2s}$ tends uniformly to one on the support. Therefore both probabilities converge to their matched values and the score approaches 65%. For the plus family, the whole support eventually lies above the disjointness cutoff, giving exactly 50% for all sufficiently large $W$. Compactly supported receiver and marker modes suffice.

**An averaging loophole.** An effect need not preserve every generalized section pointwise if a different rule is supplied for averaging over sizes. That rule matters here. Replace the packet center by $tW$ with $t$ any fixed real number. Its gain density is still unchanged. Writing $r=(s-tW)/W$ and taking the limit under the bounded integral gives
$$
P_{\rm yes\,rule}(t)=\frac12+\frac3{20}\int_{r<-t}|h(r)|^2\,dr
$$
for the same specified decision rule. Except at $r=-t$ the detector contrast tends to its matched value on the negative side and to zero on the positive side. Every limiting score from 50% to 65% occurs. These smooth weights become insensitive to any *fixed* extra shift of $s$ in total variation as $W$ grows, by continuity of translations in the integral norm. Even this asymptotic invariance fails to select a unique answer for a bare port measurement. A separate relational anchoring or averaging rule could define an effect, but the narrow gain distribution alone does not.

This comparison holds for the formal unbounded size range. Very small or very large diamonds could fall outside a physical regulator or semiclassical approximation. The result identifies **which additional choice the near-sharp limit needs**. The same gain distribution, even arbitrarily concentrated, does not determine the statistics of an independently anchored upper receiver. The contrast survives because its pullback is not a physical effect of a single sharp sector. No waiting time, temporal pulse, or blank state accounts for the difference.

## 7. Verification and scope

[Transport.lean](Transport.lean) checks the transport implication for each smooth characteristic, the affine chart, monotonicity and support separation, the algebraic blindness argument, the port probability identities, drift and score reductions, and the Fourier phase identity. [check.py](check.py) checks 6,859 affine chart cases, 6,561 exact characteristic grids and 2,400 two-bit comparison states using rational arithmetic. Distributional transport, Fock-space reasoning, quantum gravity assumptions and the packet limits are written arguments.

The result concerns one comparison across one fixed diamond, without claiming that the universe activates a detector. Passive propagation can place a signal in a geometric port. It cannot by itself explain a durable record in a second independent material carrier. A genuinely autonomous realization would have to show which port definition, coupling and observable the observer actually has.

