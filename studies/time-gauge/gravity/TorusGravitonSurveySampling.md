# Physical sampling of a moving vacuum signature

Import `TorusGravitonSurveySampling`, namespace
`ADM.Quantum.Osgood.Pair.Survey`. The target at index $n$ includes
the actual carrier phase $Z_n=\exp(-2i n^4 u)$, where
$u=k(e^{-x}-e^{-t})$. It need not have a limit.

For $|x|,|t|\le a$, $k\ne0$, $|1/k|\le R\le n^4$, and
$54 |u|/(1-|\tanh t|)^2\le S$, `sampling_bound` gives

$$
\left|\operatorname{disk}(k\omega_i,x,t)-
  \operatorname{signature}((k,x,t),Z_n)_{j_1}\right|
\le \frac{(3 e^a+1)R}{n^4}+\frac{S}{n^2}
$$

for **every** physical site $i$ in probe group $j$. The first term
uses the exact two-endpoint disk remainder and $\omega_i\ge n^4$.
The second uses the proven group width $27/n^2$, the phase chord
bound $2|u|\,|\omega_i-\mathrm{center}|$, and the two disk denominator
bounds. At the center, the signature agrees exactly with the target
profile. No averaging over the rapidly varying carrier is involved.

`sampling_compact` supplies shared finite constants for a compact
parameter set avoiding $k=0$. `sampling` gives the resulting uniform
convergence for all twelve groups. These estimates compare mode
coefficients to signature values. Statistical errors and stability of
the inverse are separate questions.
