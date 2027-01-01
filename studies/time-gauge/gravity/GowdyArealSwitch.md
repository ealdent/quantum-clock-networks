# Changing from orbit area to a gravitational clock

The [polarized energy clock](GowdyArealCovariant.md) yields a time distribution at each log area. One can also specify its reading and obtain a state of log area, scale and radiation. [`ArealSwitch.admissible_iff`](GowdyArealSwitchState.lean) characterizes the states that correspond to a physical solution and proves uniqueness.

Fix orientation $\epsilon=\pm1$, physical history $z$ and reference log area $a$. Write $Z_{\sigma,a}(\ell,u)$ for the amplitude at $a$ with $\ell=\log L$ and momentum sign $\sigma$. At reading $q$ the two components are

$$
\chi_{\sigma,q}(\ell,b)=
 U_{\rm rad}(\ell;a,b)\,Z_{\sigma,a}(\ell,q-\epsilon(b-a)).
$$

Here $b$ ranges over log area. Radiation lives in the translation-invariant space. For **each** $a,q$ this holds almost everywhere in $\ell$ and then in $b$. The affine map has unit absolute Jacobian. It avoids evaluating a general $L^2$ class at a single prescribed point.

- [The physical map](GowdyArealSwitchState.lean) preserves inner products after summing both components.
- [The range](GowdyArealSwitchRange.lean) requires positive energy support in each component after undoing the radiation frame, the affine change of coordinate and the time transform. The inverse reconstructs both signs. [The range is independent of the reading](GowdyArealSwitchInvariant.lean).
- [Motion](GowdyArealSwitchMotion.lean) from $q$ to $r$ shifts $b$ by $d=\epsilon(r-q)$ and applies $U_{\rm rad}(\ell;b-d,b)$ to the state at $b-d$. This strongly continuous unitary action preserves the physical range.

## What an observer can compare

The law of $b$ at $q$ is the image of the clock law at $a$ under $u\mapsto a+\epsilon(q-u)$. For arbitrary $b,q,\delta$, [`reciprocal_error`](GowdyArealSwitchError.lean) proves

$$
 {\Pr}_{\chi_q}(|a+\epsilon q-B|\ge\delta)
 =
 {\Pr}_{z\text{ at }b}(|a+\epsilon Q-b|\ge\delta)
 =
 {\Pr}_{z\text{ at }a}(|Q|\ge\delta).
$$

Capital letters denote random readings. These are separately defined experiments. No joint sharp measurement of $B,Q$ is assumed.

[The energy bound](GowdyArealSwitch.lean) therefore applies in either description. At fixed $0<\eta<1/2$ and $\delta>0$, error probability below $\eta$ at even one switched reading requires homogeneous mean energy at $a$ at least $(\sqrt{1-\eta}-\sqrt\eta)^2/(2\delta)$. A band of height $C_\eta/\delta$ suffices for every reading, with the same pulse for arbitrary normalized scale and radiation input.

This is a reversible re-expression of [group-averaged histories](GowdyArealHilbert.md) in the polarized model. The range restriction matters for the [failure of sharpness](GowdyArealPrice.md). For the wider quadratic-clock setting see [Höhn, Smith and Lock](https://arxiv.org/abs/2007.00580). The derivation uses the decoupled homogeneous kinetic energy. [The second polarization](GowdyCrossClock.md) changes that Hamiltonian.
