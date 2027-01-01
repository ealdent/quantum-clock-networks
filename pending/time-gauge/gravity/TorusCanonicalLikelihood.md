# Likelihood bounds for the eight-outcome scan

Import `TorusCanonicalLikelihood` and open
`ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum`.

Let \(R=\texttt{rangeBound}\ p\ b=1+\texttt{Fock.Bounded.meterBound}\ 2\ p\ b\).
At site \(i\) with sign \(k=0,1\), `Scan.outcome_formula` gives the exact
probability \((1+(-1)^k A_i/R)/8\), where \(A_i\) is the actual mean on
the evolved state. The installed operator has norm at most \(1-1/R\) after
scaling. Hence `S.outcome_floor P h β t j` bounds every probability below
by \(m=1/(8R)\) for all frames, times and outcomes. This bound needs no
matching condition or asymptotic limit.

For \(c\ne0\), `S.likelihood P hc` combines the floor with a positive rate
\[
L=\frac{1}{8R}\frac{2}{3}(|g_1|+\sqrt2|g_2|)
  \frac{\exp(a-s)}{|\operatorname{hubble}(c)|},
\]
where \(g_1,g_2\) are the scan couplings. The two cosines give the middle
factor. The last factor bounds the derivative of `Measurement.epoch` on
the reading interval. Uniform convergence of the four actual means then
gives `S.outcome_lipschitz P hc he`. For every positive tolerance ε, all
sufficiently small positive h satisfy
\[
|P_j(t)-P_j(r)|\le L|t-r|+\varepsilon
\]
simultaneously for every matched frame, both readings and all eight
outcomes. The threshold may depend on ε. This result gives no finite-h
derivative bound and does not prescribe how h must scale with a shrinking
time separation.
