# An exact finite clock measurement for arbitrary distinct energies

Import `SplitTimeFrame`. In `ADM.Split.Clock`, [frame_nonempty](SplitTimeFrameBuild.lean) constructs a [TimeFrame](SplitTimeFrameBase.lean) for any injective list of real energies \(E_1,\ldots,E_m\). This works for incommensurate gaps. It requires no common period.

## Construction

Let \(D\) be the set of distinct positive absolute differences \(|E_i-E_l|\). Assign each gap \(g\in D\) one independent binary choice. The outcome labels are the \(n=2^{|D|}\) binary strings \(b\). Their times are

\[
 t_b=\sum_{g\in D} b_g\,\frac{\pi}{g}.
\]

All times are nonnegative. Each string keeps its own label even if different strings give the same time. For \(d=E_l-E_i\) the column overlap factors as

\[
 \sum_b e^{-\mathrm{i} d t_b}=\prod_{g\in D}(1+e^{-\mathrm{i} d\pi/g}).
\]

When \(i\ne l\), the factor with \(g=|d|\) is zero. When \(i=l\), the sum is \(n\). The identity persists under a common translation of the time labels by any real number, implemented by `TimeFrame.shift`.

## Measurement

In conjugate clock coordinates, the [measurement vectors](SplitTimeFrame.lean) have entries \(u_b(i)=e^{-\mathrm{i} E_i t_b}/\sqrt n\). The effect for label \(b\) maps \(c\) to \(\langle u_b,c\rangle u_b\). Theorems `effect_positive`, `effect_rank`, and `effect_sum` show that the effects are positive, have rank one when \(m>0\), and sum to the identity. The zero-dimensional case has the zero effect. For every clock vector \(c\), `reconstruct` and `parseval` give

\[
 c=\sum_b\langle u_b,c\rangle u_b,\qquad
 \sum_b |\langle u_b,c\rangle|^2=\|c\|^2.
\]

Equal weights in the construction do not imply equal outcome probabilities for every state. The number of labels can grow exponentially in the number of distinct gaps, and small gaps can require long time offsets. The result concerns a finite set of labels. It establishes neither a continuous time observable nor a bound independent of the energy list on the measurement duration.
