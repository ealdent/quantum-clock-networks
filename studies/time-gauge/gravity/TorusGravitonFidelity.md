# One finite overlap controls the pair lowering error

Import `TorusGravitonFidelity` and open `ADM.Quantum.Osgood.Pair`.
The five modules depend on `TorusGravitonShift` and `TorusGravitonOverlapBase`.
Take any unit vector \(x\) of the neutral Hilbert space, any site \(i\),
any \(n\in\mathbb N\) and any \(z\in\mathbb C\) with \(r=|z|\le1\).
Write \(L=n+1\), \(D=\mathrm{down}\ i\ n\) and
\[
  F=\operatorname{Re}\bigl(\mathrm{overlap}\ L\ z\
           (\mathrm{unitEntry}\ i\ x.\mathrm{val})\bigr).
\]
Then `fidelity_loss_bound i n hx hz` proves
\[
                   \|D x-zx\|^2\le4(1-F).
\]
`fidelity_residual_sq` replaces the right side by \(4|\mathrm{overlap}-1|\),
and `fidelity_residual` bounds the norm by \(2\sqrt{|\mathrm{overlap}-1|}\).
The estimates include \(n=0\) and \(r=1\). They need no product assumption
on the state or uniformity hypothesis about spectator occupations.
They apply independently at each cutoff, including a cutoff varying with
the semiclassical parameter.

## How the tail enters the estimate

Use the neutral pair matrix units \(E_{jm}\). The operator
\[
 B=\sqrt{1-r^2}\sum_{j=0}^{L-1}z^j E_{j0}, \qquad P=B B^*
\]
acts as the geometric column and its associated positive effect on the
selected pair. The spectators remain arbitrary.
`waveFactor_inner`, `waveEffect_square` and `waveEffect_expect` give
\[
 B^*B=(1-r^{2L})E_{00},\qquad P^2=(1-r^{2L})P,\qquad
 \langle x,Px\rangle=\mathrm{overlap}.
\]
In particular \(F=\|B^*x\|^2\). The exact identity `fidelity_loss` gives
\[
  a^2+b^2=1-F,\qquad a=\|x-Px\|,\quad b=r^L\|B^*x\|.
\]
The geometric coefficients cancel in every row except the last.
`waveFactor_defect` computes
\[
   (D-z)B=-\sqrt{1-r^2}\,z^L E_{n0}.
\]
Contractivity of \(D\) and `fidelity_boundary` therefore bound the
residual by \((1+r)a+\sqrt{1-r^2}\,b\).
Cauchy–Schwarz costs \((1+r)^2+1-r^2=2+2r\le4\) in the squared estimate.
This is why a separate boundary error is unnecessary with this finite
overlap. Normalising the truncated geometric column to unit norm would
change the overlap and remove this exact accounting of its tail.

The bound is a Hilbert-space implication. A small residual at a chosen
sequence of sites and cutoffs still requires a bound on the corresponding
finite overlap losses.
