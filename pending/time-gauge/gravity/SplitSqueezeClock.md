# Uniform squeezing fails at almost every fixed pulse duration

Use the [uniform flat vacuum](SplitSqueeze.md) of the original curvature prescription and the [common finite-rank compression](SplitSqueezeCut.md). At index \(j\), let \(N=2j+21\), \(M=N^3\), \(q=I+dQ\), \(p=drP\) and \(\hbar=d^2r>0\). Both \(d\) and \(r\) are positive. Denote the compressed unit-lapse Wick normal by \(H\), and put
\[
 \psi(t)=\exp[-it(H/\hbar-eI)]\Omega,\qquad
 P(t)=|\langle\Omega,\psi(t)\rangle|^2 .
\]
This is a test of the regulated **constraint flow** on a kinematical state. Interpreting the parameter as proper time or as a physical clock reading would require an additional argument.

## Fixed time

Fix any refining sequence of grids, positive widths and real scalar shifts. At Lebesgue-almost every fixed real \(t\), **no unit vector** \(v\) has \(|\langle v,\psi_j(t)\rangle|^2\to1\). Even a freely chosen phase at every grid cannot make this sequence converge in norm. A universal \(\epsilon>0\) works in the stronger conclusion
\[
 \text{for almost every } t,\quad
 \forall\,\|v\|=1,\quad
 |\langle v,\psi_j(t)\rangle|^2<1-\epsilon
 \quad\text{for infinitely many } j.
\]
See [`fast`, `no_ray`, `no_vector` and `no_return`](SplitSqueezeFixedTime.lean) and [`Fast.miss`](SplitRayLimit.lean). A subsequence fixed in advance is allowed. The exceptional null set may depend on the whole sequence. This allows isolated returns, including \(t=0\), and does not exclude subsequences chosen *after* observing the time. No decay to zero of the survival probability is asserted.

## How short is short?

Write \(\rho=d^2 M\) and
\[
 S=d^2\sqrt M\left[N^2(1+\rho^3)+r^2(1+\rho^4)\right],
 \qquad F=S/\hbar .
\]
[`clock_bounds`](SplitSqueezeClock.lean) gives grid-independent positive \(a,B,T_0\) for all \(j\ge20\) and every choice of widths and energy offset. The upper bound \(1-P(t)\le B(tF)^2\) holds for all times and the lower bound \(a(tF)^2\le1-P(t)\) holds for \(|tF|\le T_0\). Uniform return on \([0,T_j]\) is [equivalent](SplitSqueezeWindow.lean) to \(T_j F_j\to0\).

At prescribed \(\hbar_j>0\), [`optimal_window`](SplitSqueezeBestWindow.lean) proves that **some** uniform widths achieve this return if and only if
\[
 T_j N_j^{5/2}(1+\hbar_j N_j^2)\longrightarrow0 .
\]
The [explicit choice](SplitSqueezeOptimize.md) \(r=N(1+\hbar N^2)\), \(d=\sqrt{\hbar/r}\) is within a factor two of the frequency lower bound. At fixed positive \(\hbar\) this requires \(o(N^{-9/2})\). Even for \(\hbar N^2\) bounded it requires \(o(N^{-5/2})\).

## Proof

1. The [degree-ten kinetic term](SplitSqueezeTen.md) and [degree-eight potential](SplitSqueezeEighth.lean) control the two highest powers of \(\rho\). The latter uses [coherent evaluation](SplitCoherent.md) and four localized metric configurations. [Separating the two terms](SplitSqueezeBandControl.lean) gives \(S\le C\|H\Omega\|\) uniformly, even as \(\rho\) becomes large.
2. The [fourth moment estimate](SplitLocalFour.md) controls the second iterate of \(H/S\) on the vacuum. The cap preserves both iterates once \(j\ge20\). These [two bounds](SplitSqueezeClockBase.lean), centering and [a Taylor remainder for the unitary](SplitLocalPulse.md) give the short pulse.
3. Set \(L(x,y)=1-|\langle x,y\rangle|^2\). For unit vectors, [projection](SplitRayTriangle.lean) gives \(L(x,z)\le2[L(x,y)+L(y,z)]\). There is a uniform \(\delta>0\) with \(L(\psi_j(0),\psi_j(t_j))\ge\delta\) for some \(t_j\to0\). If the closed set of times where all \(j\ge k\) remain within loss \(\delta/16\) of \(\psi_k(t)\) had positive measure, [Steinhaus's theorem](SplitRaySteinhaus.lean) would put every sufficiently small \(t_j\) in its difference set. The two endpoint errors and the continuous motion of the single orbit \(k\) would then force the loss for \(j\) across that interval below \(\delta\). Unitarity makes this loss depend only on the time difference. Taking the countable union over \(k\) proves the result.
