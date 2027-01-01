# Passing the small-time commutator condition to phases

Import `SlicePhase`. All results are in `ADM.Slice.GroupLaw`. Write \(K_a(Y)=e^{iaY}\). For bounded self-adjoint \(Y\), `pulse_kick hy a` proves the unitary pulse laws with inverse \(K_{-a}(Y)\).

`kick_commutator_bound hy a W` proves
\[
 \|[K_a(Y),W]\|\le |a|\,\|[Y,W]\|
\]
for every bounded \(W\). Move \(W\) along the pulse using \(r\mapsto K_r(Y)W K_{a-r}(Y)\). Its derivative is \(iK_r(Y)[Y,W]K_{a-r}(Y)\), so the real mean-value estimate between \(0\) and \(a\) gives the bound. The argument also covers negative \(a\).

`kick_pair_bound` applies this twice, giving the factor \(|a b|\) for two phases. `kick_translate` identifies each translated phase with the phase of the translated observable. Consequently `hu.quiet_pair hy hw hq a b` transfers the small-time condition to arbitrary phase strengths on two self-adjoint readings, and `hu.quiet_kick hy hq a` gives the inverse pair for one reading.

Conversely `commute_of_kicks` recovers \([Y,W]=0\) from \([K_a(Y),W]=0\) for all real \(a\) by differentiating in \(a\) at zero. The only differentiation here is in the auxiliary phase parameter. There is no assumption that the reading has a derivative in physical time.
