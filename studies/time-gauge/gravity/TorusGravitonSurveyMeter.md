# A joint instrument for the six survey frequencies and amplified phase

Import `TorusGravitonSurveyMeter` and open `ADM.Quantum.Osgood.Pair.Survey`.
The base module uses the cluster and array constructions and the disjoint-support
lemmas of `TorusGravitonCentralBuilt`.

`meter n m` uses twelve primary channels and a separate wedge channel.
At each tag the polarization indexed by 0 measures the real component
and the polarization indexed by 1 measures the imaginary component.
Each group uses the quadrature of the averaged shifted operators.
`meter_built` locates each of these observables on its own group.
`group_disjoint` and `group_wedge` then give `meter_commute`; `meter_sa` and
`meter_norm` complete the hypotheses of the product construction.
`meter_povm n m l` gives one physical POVM on the neutral space with
\((l+1)^{13}\) possible records. `primary` returns six complex numbers.
`secondary` multiplies the raw wedge output by \(A=4m^5\).

For a unit vector \(x\), `probe_bound hn m hx j h` takes the assumption
\(\|(\mathrm{down}_{i,n}-z)x\|\le\epsilon\) on all \(n>0\) sites of
one group. It bounds the squared residual of its quadrature at
\(\operatorname{Re}(\tau z)\) by \(\epsilon^2+1/(2n)\).
The second term comes from the diagonal contribution to the commutator
of the average with its adjoint. There is no independence assumption.

For the wedge, `secondary_moment` proves the exact identity
\[
   \mathbb E[(\mathrm{secondary}-z)^2]
   =\|(A P_m-z)x\|^2+\frac{A^2}{l}\left(\|x\|^2-\|P_m x\|^2\right)
\]
with \(P_m=\mathrm{phaseMeter}(m)\) and \(l>0\).
For \(m>0\) and \(\|x\|=1\), suppose each primary squared residual is
at most \(D\) for the respective component of \(g\in\mathbb C^6\), and
\(\|(A P_m-z)x\|^2\le B\). `survey_bound hm hl hx hδ hη hD hB hs`
bounds the probability of any record set excluded whenever
\(\|\mathrm{primary}-g\|_\infty<\delta\) and
\(|\mathrm{secondary}-z|<\eta\) by
\[
      \frac{12D+12/l}{(\delta/2)^2}+\frac{B+A^2/l}{\eta^2}.
\]
The amplifier noise cost thus occurs only once. The theorem is conditional
on the stated vector residuals and the deterministic exclusion criterion
for the selected decoder.
