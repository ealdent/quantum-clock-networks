# Scale and vacuum pairs in the finite TT chart

Import `ScaleTTPair` in `ADM.Quantum.ScaleTT`. Fix a finite set of tensor sites `S`,
a `LatticeChart.Chart S s c` called `u` and a scale satisfying
`Inside s u.t ((r,0,0) : Input S)`. Write \(a=e^r\), \(k=|p|>0\) for the
chosen nonzero lattice ray, \(w_i>0\) for the frame width and
\(\hbar=\text{unit}^2>0\). A site includes a polarization. The two circular
labels \((i,+),(i,-)\) have opposite momentum.

## Exact low entries

`ScaleTTPairHessian` differentiates the actual coherent kernel
\(e^{\sum |z|^2} H(r,q(z),p(z))\). The chart value and all vertical first
derivatives of \(H\) vanish at the origin. Thus the vertical Hessian equals
the pullback of `Chart.hessian`, including its normalization. The higher
terms of the chart Hamiltonian cannot contribute to these entries.

`ScaleTTPairChannels` and `ScaleTTPairJet` compute the circular directions
and normalized Bargmann jets. Define
\[
 P_i=\hbar\left(\frac{a k^2}{4w_i^2}-\frac{w_i^2}{a^3}\right),\qquad
 E_i=\hbar\left(\frac{a k^2}{4w_i^2}+\frac{w_i^2}{a^3}\right).
\]
The vacuum entry and all one-creation entries vanish. For circular labels
\(j,l\), `matrix_two_vacuum` gives \(P_{j.1}\) when \(l\) flips the sign
of \(j\) at the same site and zero otherwise, including repeated labels.
`matrix_one_one` gives \(\delta_{jl} E_{j.1}\). The opposite labels are
distinct and their two-occupation factorial weight is one.

`ScaleTTPairMatch` and `ScaleTTPairBlocks` prove
\[
 E_i^2-P_i^2=(\hbar k/a)^2,\qquad
 E_i\ge\hbar k/a,\qquad
 E_i=\hbar k/a \iff P_i=0 \iff w_i^2=a^2 k/2.
\]
`matrix_two_zero_iff` is the iff for every two-creation occupation.
`matrix_low_zero` covers every vacuum column entry of cardinality at most
two. This removes the lowest orders when isolating a cubic entry. It says
nothing about whether that cubic entry itself vanishes.

## A fixed frame and a retuned frame

`ScaleTTPairFrames` defines `Frame.instant` and `Frame.wide`. At the
reference scale the former realizes the minimum for every site. The latter
has \(w_i^2=a^2 k\), giving \(P_i=-3\hbar k/(4a)\neq0\).
With the matched frame held fixed at reference \(r\), the response at \(t\)
is \(\hbar k(e^{t-r}-e^{-3(t-r)})/(2e^r)\).
`matrix_pair_fixed` proves slope \(2\hbar k/e^r\) at \(t=r\).
`matrix_pair_tracking` proves slope zero if the frame is retuned at each
scale. For any fixed frame `matrix_pair_deriv` gives \(P_i'=2E_i-P_i\),
and `matrix_pair_lt_iff` proves the signed entry is strictly increasing
between any two allowed scales. The unique possible zero is
\(r=\log\sqrt{2w_i^2/k}\) provided the chart contains it.

## Removing the width without a charged one-particle input

The diagonal \(E_i\) is algebraically useful but its one-particle
occupation carries momentum. `matrix_scale_neutral` uses only two
vacuum-to-opposite-pair entries, in frames with the same unit at widths
\(w,2w\). If the signed entries are \(P,Q\), then
\(E_i=(17P-8Q)/15\) and \(r=\log(\hbar k/\sqrt{E_i^2-P^2})\).
The frame choices are independent of the unknown scale.

Phase information can be dispensed with at the price of a third width.
Let \(I_0,I_1,I_2\) be the squared moduli of the pair entries at widths
\(w,2w,4w\). `matrix_intensity_contrast` and `matrix_scale_intensity` give
\[
 C=\frac{32(I_0+I_2)-514 I_1}{225}=(\hbar k/a)^2,\qquad
 r=\log(\hbar k/\sqrt C).
\]
`matrix_intensity_error` bounds the absolute error of \(C\) by
\(578\epsilon/225\) if each squared modulus is known to absolute error
\(\epsilon\). A scale error bound would additionally require control of
the contrast away from zero.

These identities use the specified coherent kernel separately in each
frame. They require calibrated \(\hbar\) and the wave number. The squared
moduli are matrix data. Interpreting them as short-time transition
probabilities needs an evolution and preparation model. No equivalence
between different frame quantizations, infinite-cutoff limit, or
identification of logarithmic scale with proper time follows here.
