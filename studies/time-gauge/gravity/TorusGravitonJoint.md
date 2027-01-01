# A joint finite measurement in the neutral Hilbert space

`TorusGravitonJoint.lean` exports `ADM.Quantum.Osgood.Pair.Joint`.
Use two commuting self-adjoint contractions \(K,L\) on `Sample.Hilbert`.
The experiment takes one input state \(x\) and reports two binomial indices
\(k,j\in\{0,\ldots,m\}\). Its effect is

\[
 F_{kj}=E_k(K)E_j(L),\qquad
 E_k(K)=\binom{m}{k}\left(\frac{1+K}{2}\right)^k
                         \left(\frac{1-K}{2}\right)^{m-k}.
\]

`povm` proves `Sample.IsPOVM` after flattening the pair of indices.
`marginal_first` and `marginal_second` are operator identities. For a
unit vector, `prob` gives the Born probability and `event` sums the
corresponding effects over any finite event. The construction needs
no assumption of statistical independence.

## Why positivity holds

Write \(q(x)=\mathrm{Re}\langle x,Ax\rangle\) for any bounded positive
form commuting with \(K\). Applying positivity to \(x-K^2x\) gives
\(q(K^2x)-q(Kx)\ge q(Kx)-q(x)\). A positive first difference would imply
unbounded growth along powers of \(K\), contradicting
\(q(K^nx)\le\|A\|\|x\|^2\). Thus \(q(Kx)\le q(x)\). Applying positivity
to \(x\pm Kx\) then proves positivity after multiplication by
\((1\pm K)/2\). Iteration proves positivity of the product effects.
`TorusGravitonJointPositive` imports only `TorusGravitonSampleFixed`.

## Calibration and risk

For \(m>0\), let \(U=2k/m-1\), \(V=2j/m-1\).
`mixed_moment` gives \(\mathbb E[UV]=\mathrm{Re}\langle x,KLx\rangle\).
For a unit input, arbitrary target \(y,z\), and any real gain \(C\),
`loss_eq` gives

\[
\mathbb E[(U-y)^2+(CV-z)^2]
 =\|(K-y)x\|^2+\|(CL-z)x\|^2+
   \frac{1-\|Kx\|^2+C^2(1-\|Lx\|^2)}{m}.
\]

For \(\varepsilon>0\), `failure_bound` (nonnegative gain) and
`failure_bound_signed` (arbitrary gain) give

\[
\Pr\bigl(|U-y|\ge\varepsilon\ \text{or}\ |CV-z|\ge\varepsilon\bigr)
\le \frac{\|(K-y)x\|^2+\|(CL-z)x\|^2+(1+C^2)/m}{\varepsilon^2}.
\]

`decoded_bound` transfers this guarantee to any deterministic decoder
whose failure event avoids the open success rectangle. The gain may be
zero. The operator identities hold on arbitrary input vectors. Unit norm
is required for the probability interpretation.

The two observable choices, their commutation, the residual estimates
on the chosen states, and the inverse from signals to geometry are inputs
to this generic result. Increasing the measurement resolution reduces the
binomial noise term. It cannot on its own remove intrinsic state spread.
