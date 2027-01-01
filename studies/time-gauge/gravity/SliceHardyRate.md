# Positive-frequency rate for the homogeneous shear clock

Import `SliceHardyRate`. The results are in `ADM.Slice.Hardy`. They use
`SliceFamily`, `SliceSignalRate` and `SliceHardyBoost`. The preparation lives in
`Hardy.Space`. The probability in these theorems is the existing Born probability
`Family.probability q (embed ψ) t`, evaluated with the same binary effect at each
time. The inclusion intertwines the positive-frequency and full translation groups.

## One state for the whole interval

For a launch `q` let \(v>0\) be its `Readout.speed`. For every \(0<δ<1\),
`exists_band_rate q hδ` gives a finite integer \(N\) and one unit vector \(\psi\)
such that its Fourier support stays in \([1,2N+1]\) at every translation time,
and
\[
 P_\psi(t)-P_\psi(r)\ \ge\ (1-δ)v(t-r),\qquad -T/4\le r\le t\le T/4.
\]
The support statement is almost everywhere, in the frequency convention of
`fourier_flow`. For any fixed unit input supported in \([-T/8,T/8]\),
`exists_band_uniform` even permits choosing the same state across all launches
admitting that input. The support in *time* refers to the reference input.
The positive-frequency state itself need not have compact time support.

`exists_band` approximates the reference vector in norm by a normalized
two-sided Fourier truncation on \([-N,N]\), then shifts its frequencies by
\(N+1\). The shift changes no multiplication expectation. The same prepared
state approximates every bounded multiplication expectation to within any
specified positive multiple of the operator norm. `InBand.flow` proves invariance
of its band using the exact Fourier action.

## Error control even at arbitrarily short separations

`cut_scale` and `cut_lipschitz` give one Lipschitz constant for the smooth terminal
cutoff at every positive scale. `shear_increment` therefore gives a universal
\(K=\) `rateFactor` with
\[
 \|Y_t-Y_r\|\le K v |t-r|,\quad Y_t=\mathrm{Family.shear}(q,t).
\]
`shear_lipschitz` exports the usual existential bound. `shear_ae` and
`shear_sub_ae` give the almost-everywhere multiplier formulas.

For the specific normalized Hardy packets, put
\(e_n=\|1_{(-\infty,-n)}\widehat \xi\|_2\).
`packet_bias` bounds the absolute reading error by \(e_n\).
Applying the estimate directly to the increment multiplier gives the stronger
`packet_increment_error`
\[
 \big|(P_n(t)-P_n(r))-(P_\xi(t)-P_\xi(r))\big|
 \le 4 K e_n v\, |t-r|.
\]
These two estimates hold for all real times without any support assumption.
For a supported unit input, `packet_rate_finite` gives rate
\((1-4 K e_n)v\) on the inner window. `packet_rate_uniform` and
`packet_rate_loss` give every relative loss \(δ>0\) eventually, and `packet_rate`
specializes to half the original rate. One threshold suffices over all ordered
pairs, including arbitrarily small time differences.

The finite upper frequency can depend on the desired accuracy and reference
input. There is no assertion of a uniform energy budget as \(δ\) decreases, or
of compact frequency support for the original one-sided packets. These are
bounds on probabilities in the prescribed homogeneous history model. They do
not establish single-shot time reconstruction or derive the history from
quantized gravitational constraints.
