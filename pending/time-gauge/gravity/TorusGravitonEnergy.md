# Uniform energy growth for matched wave widths

Import `TorusGravitonEnergy` for `ADM.Quantum.Osgood.Pair.energy_growth`.
Fix a window `w : Window u a` and a positive common shear width `ρ`.
For every frame with wave widths \(\beta_i=e^s\sqrt{K_i/2}\), every
neutral vector \(x\) with \(\|x\|\le 1\), and every \(|t|\le a\),
the exact evolved expectation \(\mathcal E(t)\) defined by
`Noise.loadEnergy β ρ w x t` satisfies
\[
  \mathcal E(t)\le C\,\mathcal E(0).
\]
One \(C>0\) works for all such frames and vectors, independently of
the Planck scale \(\hbar=\beta_{\mathrm{unit}}^2\). The widths use the
initial scale \(s\) throughout the window. An estimate of the initial
expectation is a separate input.

## Why the frequency weights change

Write \(K=K_b\ge1\) for the frequency of a band, with \(K=1\) for
a shear. For a physical differential \(L\), let \(Q_b(L)\) and
\(P_b(L)\) be the sums of the absolute position and momentum readings
(`posBand` and `momBand`). For a wave, the two parts of a raw directional
derivative carry factors \(\beta_i^{-1}\) and \(\beta_i\), respectively.
`ClipBound.test` controls each part separately by the same Jacobian
bound \(J\). Thus `Pair.matched_gradient` bounds the dilated Wirtinger
derivative of a realized observable \(F\) by
\[
  K\,|\partial_i F|^2
  \le \hbar\,G\bigl(Q_b(L)^2+K^2P_b(L)^2\bigr),\qquad
  G=2J^2\left(2/\rho^2+2\rho^2+2e^{-2s}+e^{2s}/2\right).
\]
Here \(L\) is evaluated at the clipped finite section of the dilated
label. The two terms containing \(\rho\) cover the shear directions.

At scale \(r=s+t\), set \(V=\mathtt{vacuumJet}\ d\) and
\(H=\mathtt{clockJet}\ u\ d-(-e^r/c)V\). Subtracting this scalar
multiple of the energy operator leaves its commutator with the energy
unchanged. Take weights \(K\) for the remainder and \(1/K\) for the
energy in `Fluct.tower_comm`. After factoring out \(\hbar G\), the
two costs are bounded by
\[
\begin{aligned}
  Q_b(H)^2+K^2P_b(H)^2 &\le K^2 |H|_b^2,\\
  K^{-2}Q_b(V)^2+P_b(V)^2 &\le K^{-2}|V|_b^2
       +8 I(r)^2\|p_b\|^2 ,
\end{aligned}
\]
where \(|L|_b=Q_b(L)+P_b(L)\), \(I(r)=4e^{-4r}\), and
\(\|p_b\|^2=\mathtt{bandSquare}\ d.2.2\ b\). The second inequality uses
`vacuum_momentum`, whose individual readings are \(2I(r)p_{b,k}\).

## Summation and evolution

`Noise.einstein_sum` supplies a constant \(D\) for the two terms with
\(|H|_b\) and \(|V|_b\). By `bandSq_sum` the extra term sums to at most
\(16 I(r)^2\) times the physical momentum mass. The energy \(E\) contains
\(I(r)\) times that mass, and \(I(r)\le T=\mathtt{timeBudget}\ s\ a\).
Consequently `Pair.expense_sum` gives a bound of \((D+16T)E\) on every
finite set of bands. `Noise.tally` counts each band at most twice.

The factor \(\hbar\) cancels in the scaled commutator estimate. After
`Noise.limit_meter` and `Noise.limit_clock` pass to the full operators,
`Pair.matched_bracket` has multiplier \(M=2G(D+16T)\). The explicit
time derivative of the meter costs another \(4\), so `Pair.matched_rate`
gives \(|\mathcal E'(t)|\le(4+M)\mathcal E(t)\).
`Noise.gronwall` then gives \(C=\exp((4+M)a)\) in both time directions.
