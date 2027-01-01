# A shear–wave signal on the full neutral space

Import `TorusClockWave` for the probability theorem. Its input energy is the
[bounded continuation](TorusClip.md) on the full physical Hilbert space.
The matrix results are in `ADM.Quantum.AntiWick.Infinite.Signal`.

## Physical question

Does continuing the Hamiltonian by clipping each mode separately leave any
detectable coupling between a shear and a genuine gravitational wave after
the infinite Gaussian average and restriction to zero translation charge?

Fix a reduced atlas, its central log scale \(s\), any valid clipping window,
positive shear width \(\rho\), positive wave widths \(b_j\), and one
nonconstant tensor site \(j\) of either polarization. Set \(m=\sqrt{\hbar}>0\).
Write \(A_m\) for **Clip.energy (dial b m) ρ ha s** on the full neutral space.
The two signs of \(j\) are travelling-wave labels with opposite charges.
Use the four occupations
\[
  |0\rangle,\quad |H\rangle,\quad |LR\rangle,\quad |HLR\rangle
\]
for the vacuum, one homogeneous shear quantum in slot \(g\), one opposite
pair, and all three. All four have zero total momentum. Only the input and
detector have finite support. The operator integrates the continued symbol
over every spectator mode.

## What survives

For each \(g\), take the real part of
\[
 D_g(A)=\langle HLR|A|LR\rangle-\langle H|A|0\rangle
       -\langle HLR|A|0\rangle-\langle H|A|LR\rangle .
\]
Let \(w_g\) be the five coordinates of the homogeneous shear
\(\delta-3kk^{\mathsf T}/|k|^2\) for the wavevector of \(j\).
The theorem **mixed_limit** proves
\[
 \lim_{m\downarrow0}m^{-3}\sum_g w_g\,\Re D_g(A_m)
   = A_* := 4e^{-3s}\frac{\sqrt{2}}{\rho}\,b_j^2 >0 .
\]
The theorem **interaction** gives one fixed \(g\) for which, for all
sufficiently small \(m>0\), every bounded comparison \(B\) with four-slot
compression \(L\otimes I+I\otimes R\) obeys
\[
 \|A_m-B\|> (A_*/24)m^3 .
\]
The comparison can vary with \(m\), act arbitrarily on other states, and
include an energy offset. The proof uses the actual mixed matrix entries.
A single nonzero transition alone could come from an uncoupled energy.

The theorem **fixed** supplies one \(g\), one of the following orthonormal
pairs \(x,y\), and a fixed choice of sign of \(y\)
\[
 (|HLR\rangle,|0\rangle), \qquad
 \left(\frac{|HLR\rangle-|H\rangle}{\sqrt 2},
       \frac{|LR\rangle+|0\rangle}{\sqrt 2}\right).
\]
They satisfy \(\Re\langle x,A_m y\rangle>(A_*/24)m^3\) throughout
one positive interval \(0<m<\varepsilon\). The sign choice and pair can
depend on the fixed atlas, widths, window and site. Neither depends on \(m\).
With the convention \(\kappa=(-4/c)/m^2\), take \(z=i\) for \(c<0\)
and \(z=-i\) for \(c>0\). The same theorem bounds
\[
 \kappa\,\Im\!\left(z\langle x,A_m y\rangle\right)>
   |{-4}/c|\,(A_*/24)m .
\]
For the normalized preparation \((x+zy)/\sqrt2\) and the yes/no projection
onto \(x\), **TorusRead.initial_slope** identifies the left side as the
initial log-scale derivative of the Born probability. The initial probability
is \(1/2\). The theorem **aligned_limit** also gives a finite, strictly
positive limit of the real matrix element divided by \(m^3\) for a fixed
pair. Thus the corresponding sensitivity is of order \(\sqrt{\hbar}\).

## An actual clock on a common interval

`ADM.Quantum.TorusAtlas.Clip.Clock.witness` joins these results to the
[decoder and repetition bounds](TorusRead.md). For every fixed site it
gives **one** preparation and projection of the form above, fixed even as
\(\hbar\) varies in a sufficiently small positive interval. At each such
\(\hbar\) the probability \(P\) satisfies
\[
 P(s)=1/2,\qquad v=P'(s)>|4/c|\,(A_*/24)\sqrt{\hbar}.
\]
There is a closed interval about \(s\), inside the classical scale window,
on which the continuum probability and all sufficiently large finite
sections are strictly increasing with derivative greater than \(v/2\).
The certified interval can depend on \(\hbar\). For any scale tolerance
\(\eta>0\), the continuous inverse of the limiting curve, clipped to its
range, obeys
\[
 \Pr(|\widehat r-r|>\eta)\ \le\ \frac{4}{N(v\eta)^2}
\]
for all true \(r\) there, all \(N>0\) independent trials and every cutoff
above a threshold that may depend on \(\eta\). The error bound concerns
re-prepared states, with the same detector on every trial. The signal
may become expensive to resolve as the unit tends to zero.

## Why the infinite tail does not erase the term

1. **pressure** uses the actual agreement of finite and infinite reduced
   Hamiltonians and the finite shear-gradient limit. A one-variable
   Cauchy mean-value argument converts the quadratic force limit into
   the mixed third derivative. On either unscaled standing momentum
   direction it is \(4e^{-3s}\) against the projected shear.
2. **read_physical** writes \(\Re D_g\) as the full Gaussian integral with
   weight \(\Re H\,K\), where now \(H,L,R\) denote independent unit
   complex Gaussian labels and
   \(K=|L|^2|R|^2-1-2\Re(LR)\).
   This centered kernel annihilates every contribution independent of
   the selected pair, even when all other labels are present.
3. Sign symmetry gives a first centered difference in the shear and a
   second centered difference in the waves. **stagger_mean** applies the
   ordinary mean-value theorem three times. **Panel.integral_limit** uses
   the compact analytic bound, pointwise convergence of the spectator
   background, and a dominating integrable polynomial in just the three
   labels. No interchange of an infinite Taylor expansion and integration
   enters the argument.
4. In standing coordinates
   \(v=(\Re(L+R),\Im(L-R),\Im(L+R),-\Re(L-R))\),
   **Gaussian.pulse_cov** computes
   \(\mathbb E[Kv_iv_j]=\operatorname{diag}(0,0,2,2)_{ij}\).
   The shear contraction contributes \(1/2\). Thus **Panel.response**
   selects the mean of the two calibrated momentum derivatives, with
   all position terms gone. **TorusAtlas.Clip.Pressure.panel** verifies
   the hypotheses for the concrete clipped energy.
5. The difference of the two candidate real transition amplitudes before
   orienting \(y\) is \(\Re D_g/2\) by **difference**. A second centering
   argument for \(\Re(HLR)\) uses the charge selection rule after setting
   the pair to zero. This proves separate cubic limits for both candidates.
   Since \(\sum_g w_g^2=6\) and \(\sum_g |w_g|<6\), one shear and one
   candidate have limiting magnitude greater than \(A_*/24\).

## Scope

This tests a particular bounded continuation and anti-Wick quantization of
a classically reduced Hamiltonian. It recovers a local cubic interaction of
that Hamiltonian. It does not show that all quantum labels lie in the
classical chart or that other continuations have identical finite-\(\hbar\)
dynamics. The site is arbitrary but fixed before taking the small-\(m\)
limit. No common threshold over all infinitely many sites is proved.
The reading uses the chosen log-scale branch and a calibrated preparation.
It establishes local sensitivity, leaving global time reconstruction and
the selection of a clock by unreduced constraints open.
