# A signed de Sitter wave and its squeezing parameter

Import `TorusGravitonWave` and use `ADM.Quantum.Osgood.Pair`. For any real
\(k\ne 0\), `v_squeeze hk` proves `Squeeze k (v k)`. The same formula
works for negative frequencies. The estimate `v_scaled_bound hk t` gives
\[
  |v(k,t)+\tanh t|\, |k|\cosh t \le \frac32
  \qquad (t\in\mathbb R).
\]
Thus `v_uniform_global` proves uniform convergence to \(-\tanh t\) on the
entire real line as \(|k|\to\infty\). Use `v_uniform T` to restrict to
\(|t|\le T\). The simpler `v_bound hk t` gives \(2/|k|\), so
\(|k|>2/\varepsilon\) suffices for every \(t\) when \(\varepsilon>0\).

## The normalized wave

Put \(\theta=k(1-e^{-t})\), \(s=\sin\theta\) and \(c=\cos\theta\).
`TorusGravitonWaveMode` defines
\[
 H=c+i(s+c/k),\qquad P=-s+i(c-s/k),\qquad
 q=e^{-t}H-P/k,\qquad p=e^tP .
\]
The auxiliary pair satisfies \(H'=ke^{-t}P\) and \(P'=-ke^{-t}H\).
Differentiating the two physical variables gives
\[
 q'=ke^{-3t}p,\qquad p'=-ke^t q,\qquad q(0)=1,\quad p(0)=i .
\]
In particular \(p=e^{3t}q'/k\) and \(q'(0)=ik\). The theorem `q_tt`
gives the second derivative. For every continuous real-linear functional
\(L:\mathbb C\to\mathbb R\), `q_tt_real hk L t` proves that \(y=L(q)\)
satisfies
\[
 y''+3y'+k^2 e^{-2t}y=0 .
\]
Take `Complex.reCLM` or `Complex.imCLM` to obtain the two real solutions.

## The quotient and its sign

Write \(N=q+ip\) and \(D=q-ip\). The identity
\(\operatorname{Im}(\overline q p)=\operatorname{Im}(\overline H P)=s^2+c^2=1\)
gives \(|D|^2-|N|^2=4\). In particular \(|D|\ge2\) and \(|N|<|D|\)
at every time. These are `wave_wronskian`, `wave_gap`, `wave_den_bound`
and `wave_num_lt_den`.

The coefficients in `TorusGravitonBase` satisfy \(A+B=ke^t\) and
\(A-B=ke^{-3t}\). Consequently `wave_num_deriv` and `wave_den_deriv` give
\[
 N'=-i(AN+BD),\qquad D'=i(AD+BN).
\]
The quotient \(v=N/D\) starts at zero, has modulus less than one and
obeys \(v'=-i(2Av+B(1+v^2))\). This is exactly the motion in `Squeeze`.

## Why the error is uniform in time

Multiplying by \(D\cosh t\) turns \(v+\tanh t\) into
\(e^tq+i e^{-t}p=H+iP-p/k\). Since \(k(H+iP)=s+ic\),
`wave_cancellation` gives the exact identity
\[
 k\cosh t\,D\,(v+\tanh t)=s+ic-p.
\]
The first term \(s+ic\) has modulus one. Also \(2ip=N-D\), so
\(|p|\le(|N|+|D|)/2\le|D|\). Dividing by \(|D|\) bounds the scaled
error by \(1/|D|+1\le3/2\), with no dependence on the time window.

The frequency filter in Lean is `Filter.comap (fun k : ℝ => |k|) Filter.atTop`.
For any sequence with `hk : Tendsto (fun n => |k n|) atTop atTop`, the
pointwise limit follows from
`(v_uniform_global.tendsto_at t).comp (tendsto_comap_iff.mpr hk)`.
This estimate concerns the squeezing parameter itself. Derivatives need
separate analysis since \(v'(k,0)=0\) while \((-\tanh)'(0)=-1\).
