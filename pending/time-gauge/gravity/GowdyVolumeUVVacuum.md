# Measuring the launch domain

Stay in the [regular frame](GowdyVolumeUVFrame.md). Write $V_s(a,b)$ for evolution with affine origin of slope $s$, $\Omega$ for the radiation vacuum in this frame and $p$ for a square-integrable scale momentum packet. The sector still has balance at each frequency.

## Every strong derivative solves the operator equation

If $X(t)=V_s(a,t)x$ has a norm derivative at a single $b$, then
$$
 X(b)\in D(H_{s,b}),\qquad i X'(b)=H_{s,b}X(b).
$$
[`differentiable_row` and `rowData_eq`](GowdyVolumeUVSecant.lean) need no assumption that the state was built from regular words. In particular the dense transported family of all-time differentiable data and the entire strong solution domain agree.

The proof restarts at $b$. Convergence of secants in the direct integral gives one sequence of readings along which the secants converge in norm in almost every fibre. At such a momentum, differentiate the conserved overlap against each initial word along that sequence. This puts the state and its candidate energy into the [adjoint graph](GowdyHistoryTangent.lean). [Self-adjointness](GowdyVolumeUVFrozen.md) gives the result. There is no intersection over uncountably many exceptional sets of momenta. The test on arbitrary words happens **after** fixing a good momentum.

## A sharp converse for the regular vacuum

For $x=p\otimes\Omega$ each of the following holds exactly when the other two do.

* $V_s(A,b)x$ is differentiable in norm at $b=A$.
* $x$ belongs to the domain of the instantaneous Hamiltonian $H_{s,A}$.
* $M_2=\int_{\mathbb R} k^2 |p(k)|^2\,dk$ is finite.

The [derivative](GowdyVolumeUVVacCriterion.lean) is $k p(k)[i s\Omega+T_A]$ with $T_A$ the [radiation tangent](GowdyVolumeUVDerivativeNorm.lean) orthogonal to the vacuum. [Its squared norm](GowdyVolumeUVVacDomain.lean) is $M_2(s^2+\|T_A\|^2)$, where
$$
 \|T_A\|^2=\left(\frac{e^{-A}}{32\pi}\right)^2 \sum_{\nu=1}^{\infty}\nu^{-2} > 0 .
$$
This strictly positive radiation term keeps the criterion necessary at $s=0$. For sufficiency the essential estimate is a [momentum-uniform bound](GowdyVolumeUVVacLip.lean) by $C_A |k|\,|b-A|$ for the vacuum increment, followed by [weighted convergence](GowdyVolumeUVWeighted.lean). The converse for general excited data remains open here.

## An operational distinction

Normalize $p$ and project onto the complement of the radiation vacuum **in this frame**, ignoring the final momentum. For the corresponding probability $P(h)$ at $A+h$,
$$
 \lim_{h\to0,\ h\ne0} \frac{P(h)}{h^2}=M_2\,\|T_A\|^2
$$
with the usual extended value $+\infty$. The [finite case](GowdyVolumeUVVacQuadratic.lean) follows by projecting the derivative, which removes the affine phase. The [infinite case](GowdyVolumeUVVacInfinite.lean) uses a lower limit under the integral. Divergence of this ratio alone specifies no power law. The vacuum preparation and final projection both differ from the original-frame vacuum experiment that had a linear cusp. A change of representation with **both** the state and observable transported preserves probabilities.
