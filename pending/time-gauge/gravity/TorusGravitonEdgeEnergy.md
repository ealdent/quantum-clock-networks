# Energy between unknown launch and readout scales

Fix an atlas window `w` around log scale \(s\), of radius \(a\), and a
homogeneous width \(\rho\). Use the wave widths
\(\beta_i=e^s\sqrt{|k_i|/2}\) at the reference scale. Write
\(m=\mathtt{β.unit}>0\). In `ADM.Quantum.Osgood.Pair.Edge`,
`energy_bound` proves one constant \(C\ge1\) works for every \(m\),
occupation bound \(N\), unit neutral input \(y\), and offsets
\(|x|,|t|\le a\), provided every mode of \(y\) has mean occupation at
most \(N\). Put \(x_0=U(x)^{-1}y\), where \(U\) denotes `clockU`. Then

\[
  \mathtt{loadEnergy}(\beta,\rho,w,x_0,t)
       \le C (N+1) m^{9/5}.
\]

`energy_from` equivalently takes \(x_0\) as input and places the mean
bounds on \(U(x)x_0\). This is the same physical preparation at any
launch offset. It requires no occupation estimate on the backwards
image. `prepared_energy` specializes to `Prepared`, with no dependence
on the number of prepared sites or their phases.

* `TorusGravitonEdgeEnergyGrowth` parametrizes the line segment from
  \(x\) to \(t\) in either direction. From \(|f'|\le K f\) on the
  window, `gronwall_exact` gives \(f(t)\le e^{K|t-x|} f(x)\).
  `gronwall_from` uses \(2a\) instead of the actual distance.
  `energy_growth_from` applies this to the existing `matched_rate`.
* `TorusGravitonEdgeEnergyInitial` compares the energy symbols on the
  same input. Only the momentum weight \(4e^{-4(s+x)}\) changes,
  by a factor at most \(e^{4a}\). Positivity of anti-Wick quantization
  gives `launch_compare`. For small \(m\), `initial_bound` applies
  `InputMoments.initial` with \(1+\|y\|^2+N\le2(N+1)\). For
  \(m\,\mathtt{allowance}(s)>1\), compactness of the clipped chart
  gives a uniform ceiling absorbed by the same power of \(m\).
* `TorusGravitonEdgeEnergy` combines these factors. The estimate
  controls the expectation of the clipped positive energy meter in the
  given dynamics. It does not bound total occupation, remove the
  clipping, or by itself prove that the two endpoints can be recovered.
