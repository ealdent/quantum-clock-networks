# A norm obstruction for a moving bounded metric

Let \(Y\) be bounded and self-adjoint, let \(H\) be any bounded operator
on the same complex Hilbert space, and put \(D=HY-YH\). In `ADM.Slice`,
`landau H hY` gives
\[
  \|D\|^2 \le 2\|H\|\,\|YD-DY\|.
\]
`landau_zero H hY hc` takes `hc : Commute Y (H * Y - Y * H)` and concludes
\(D=0\). No self-adjointness of \(H\) is used.

`landau_centered` allows \(\|H-K\|\) in place of \(\|H\|\) whenever \(K\)
commutes with \(Y\). In particular, scalar energy shifts are immaterial.
For an arbitrary proposed first commutator \(W\), `landau_near` gives
\[
 \|D\|^2 \le 2\|H\|
     \bigl(\|YW-WY\|+2\|Y\|\|D-W\|\bigr).
\]
`landau_near_commuting` reduces this to \(4\|H\|\|Y\|\|D-W\|\) when
\(Y\) and \(W\) commute.

## Proof and scope

`SliceLandauCurve` proves a symmetric difference estimate for a
twice-differentiable curve in any real normed space. For
\(\|f\|\le C,\ \|f''\|\le B\) on the real line the remainder in
\(f(t)-f(-t)-2tf'(0)\) has norm at most \(Bt^2\). Thus
\(2t\|f'(0)\|\le 2C+Bt^2\) for \(t\ge0\). Taking \(t=\|f'(0)\|/B\)
proves the squared bound when \(B>0\). For \(B=0\), arbitrarily large
\(t\) force \(f'(0)=0\).

`SliceLandau` uses the previously constructed `TorusUnitary.Path` for
the constant Hamiltonian \(Y\). Conjugation of \(H\) gives a bounded
curve with derivative at zero \(-iD\) and second derivative a unitary
conjugate of \(YD-DY\). The auxiliary parameter exists on the whole
real line even for a metric taken at a single physical clock reading.

This is an operator-norm result. Applying it to a model requires its
velocity to be represented by that commutator, with the appropriate
units. It alone imposes no condition on an explicit time derivative,
an unbounded field, or a commutation relation tested only in one state.
