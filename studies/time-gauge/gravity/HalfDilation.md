# Log variance as a covariant reading

Import `HalfDilation` and open `ADM.Quantum.HalfFock.Dilation`. Here \(t\) is the residual variance after the polynomial quotient. The group parameter \(s\) is supplied independently.

## Obstruction and measure choice

On \(\mathbb C[t]\) suppose \(-ic\,t\partial_t\) is symmetric for a sesquilinear form \(F\), with real \(c\ne0\). Symmetry makes \((m+n)F(t^m,t^n)=0\). Thus `uncorrected_scaled` proves
\[
F(p,q)=\overline{p(0)}q(0)F(1,1).
\]
Even without positivity, the form has rank at most one. Point evaluation at zero survives. No faithful variance sector survives.

We choose the probability measure \(d\mu=1_{t>0}e^{-t}dt\). This replaces the earlier uniform band with a different rigging. There is no upper cutoff and zero carries no mass. Every open interval in the positive line has positive mass. The map `WJ` sends a polynomial to its values in \(L^2(\mu)\) and is injective with dense range. Density follows by propagating vanishing weighted moments along the real Fourier axis in steps of size less than \(1/2\), then using Fourier uniqueness. The proof applies even after discarding any fixed finite number of lowest powers.

## Dynamics and domain

The unitary `logChart` sends \(f\) to \(x\mapsto\exp((x-e^x)/2)f(e^x)\) in ordinary \(L^2(dx)\). Translation by \(x\mapsto x+s\) yields a strongly continuous unitary group. For every state, `evolution_ae` gives
\[
(U_s f)(t)=e^{s/2-(e^s-1)t/2}\,f(e^s t)\quad\mu\text{-almost everywhere}.
\]
The correction is half the weighted divergence of \(t\partial_t\). Write \(C=t\partial_t+(1-t)/2\). Then \(U_{cs}\) has norm derivative \(cC\) at zero on polynomials. The sign convention is \(U_{cs}=e^{+isA_c}\) for \(A_c=-icC\).

For \(c\ne0\), `physicalGraph c` is the closure of the polynomial graph of \(A_c\). The relation \((1-2C)t^n=t^{n+1}-2nt^n\) gives a dense resolvent range. A bounded inverse estimate and the integrated orbit equation then identify the graph closure with the strong generator. Theorems `physical_generator`, `physical_unique` and `physical_selfadjoint` give the full derivative criterion, uniqueness of the output and equality with the adjoint graph including its domain. The metric rate \(c=3/2\) uses the same results.

## Observation and scope

The projection `logEvent` multiplies by \(1_{\log t\in S}\). Its log-coordinate version `sharp` is a normalized projection-valued measure with weak countable additivity. Under \(U_{cs}\) the measured log variance shifts by \(-cs\). For the normalized constant state and a fixed real threshold \(r\),
\[
P_s(\log t>r)=\exp(-e^{r+cs}),\qquad
s=\frac{\log(-\log P_s)-r}{c}.
\]
The theorem `scaled_readout` identifies the parameter from an exact probability for that reference preparation. A single binary outcome does not recover the parameter. These results give an observable and a unitary group on the residual variance Hilbert space. They neither select this measure from the constraints nor derive an external time, nor establish a commutant on the unreduced kinematic space.
