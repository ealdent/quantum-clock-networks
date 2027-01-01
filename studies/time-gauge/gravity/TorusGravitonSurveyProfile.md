# Uniform two-endpoint profile

In `ADM.Quantum.Osgood.Pair.Survey`, `profile_error_bound` gives
\[
\left|\mathrm{disk}(k,x,t)-\mathrm{profile}(x,t,e^{-2i\theta})\right|
\le \frac{3e^a+1}{|k|},\qquad \theta=k(e^{-x}-e^{-t}),
\]
for \(|k|\ge 1\) and \(|x|,|t|\le a\). Thus `profile_limit` works for either sign
with \(M=1+(3e^a+1)/\varepsilon\).

The leading numerator and denominator have squared norm difference
\(|D_0|^2-|N_0|^2=4\). Their ratio is the stated profile. Each remainder
is bounded by the right-hand side above. The identity
\((\mathrm{disk}-\mathrm{profile})D=(N-N_0)-\mathrm{profile}(D-D_0)\)
and `TorusGravitonSurveyWaveMode`'s \(|D|\ge 2\) give the same bound for the ratio.
