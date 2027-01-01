# An exact spatial flow and the missing normal commutator

The two lapse functions \(1,\cos x_0\) at the identity metric give the shift \(X=-\sin x_0\,\partial_0\) by [`flat_bracket`](SplitOrbitLoop.lean). Its spatial flow can be implemented as a genuine continuous unitary group if the volume is allowed to vary continuously.

## From coordinates to the Hilbert space

[`Boost`](SplitBoost.lean) acts on the first coordinate by

\[
 x \mapsto x - 2\arctan\!\frac{u\sin x}{1+u\cos x},
 \quad u=\frac{e^t-1}{e^t+1},\qquad
 J_t(x)=\frac{1}{\cosh t+\sinh t\cos x}.
\]

The denominator in the arctangent stays positive. [The group law](SplitBoostFlow.lean) is global. [The generator](SplitBoostGenerator.lean) of the weight −5 lapse action is precisely \(Xf-5f\,\mathrm{div}X\). The fixed point at zero has Jacobian \(e^{-t}\). For nonzero time no strictly positive volume density is fixed. [Metric transport](SplitBoostMetric.lean) uses actual positive ADM configurations.

[Pointwise unitary actions](SplitFiber.md) on square-integrable sections give the [covariant representation](SplitOrbitClock.md). It implements every lapse and this one-parameter spatial action, including a strong limit of mixed group commutators. A sharp volume cannot embed while retaining the prescribed lapse labels. There is no nonzero invariant vector for the spatial group. This does not exclude distributional solutions.

## What is still missing

Lapse translations commute on every fibre. The [pulse comparison](SplitOrbitLoop.md) quantifies the correction needed before two proposed normal deformations could generate the required motion. Their commutator would need to change the distribution of the volume coordinate. Even attaching an arbitrary fixed spatial translation to each pulse fails. This is a necessary test at the flat bracket, with no assumption that the full algebra with dynamical metric structure functions exponentiates to a Lie group.
