# Exact first-frequency cost of a neutral preparation

Import `TorusChargeCost` and open `ADM.Quantum.AntiWick.Infinite.Packet.Cost`. The external imports are `TorusChargeEscapeWitness`, `TorusChargeTight` and `ScaleTTPairFrames`.

## Threshold

A signed circular mode \(i\) has lattice momentum \(k_i\in\mathbb Z^3\), with \(k_i=0\) on the five homogeneous slots. The quantities `freq`, `first`, `flow` and `minimum` use
\[
 \omega_i=|k_i|_2,\qquad
 M=\sum_i\omega_i|\alpha_i|^2,\qquad
 Q=\sum_i k_i|\alpha_i|^2,\qquad
 B_*=M+|Q|_2.
\]
`HasFirst α` asserts convergence of the nonnegative series for \(M\). It implies square summability and absolute convergence of each charge component. The cost observable on an occupation \(\mu\) is \(h\sum_i n_i(\mu)\omega_i\). Here \(h>0\) is the semiclassical parameter of `Localized`. We use the same neutral Hilbert space, occupation coefficients and invariant localization tests throughout.

The following conditions are equivalent for any target and real budget \(B\).

* `HasFirst α` holds and \(B\ge B_*\).
* `Hard α B` holds. A single localized family has finite occupation support at each parameter and obeys the two simultaneous support bounds
  \[
  h\sum_i n_i\le\sum_i|\alpha_i|^2,\qquad h\sum_i n_i\omega_i\le B
  \]
  for every positive \(h\).
* Some localized family has limiting upper expected cost at most \(B\).
* Some localized family has expected cost at most \(B\) along arbitrarily small positive \(h\).

See `hard_iff`, `mean_iff`, `frequent_iff` and `actual_iff`. `Within` tests all finite partial sums of the expected cost. `actual_iff` proves eventual summability and the equivalent bound on ordinary expectations, avoiding any use of a totalized divergent sum. `endpoint` keeps exact vacuum orthogonality at every parameter for a nonzero target and imposes both caps for all sufficiently small positive \(h\). `global_endpoint` permits a vacuum fallback at larger parameters. The case \(M=0\) includes nonzero homogeneous labels.

The lower bound is stronger than a bound in expectation. For every localized family and every \(B<B_*\), the probability of cost at most \(B\) vanishes (`necessary`, `lower`). For divergent first moment the cost tends to infinity in occupation probability (`unbounded`). These claims allow entanglement, arbitrarily many occupied modes and arbitrary occupation tails.

## Proof

For each \(|d|\le1\), the tilted weights \(\omega_i+d\cdot k_i\) are nonnegative. Exact neutrality leaves their total cost unchanged on every occupied configuration. Fixed finite partial sums converge in probability by the existing occupation limit for localized states. Exhausting the modes therefore gives a lower bound \(M+d\cdot Q\). Taking \(d=Q/|Q|\), with zero direction at zero charge, gives \(B_*\). This also proves the sign convention for the surcharge.

For the converse, shrink a finite section by a factor \(0<r<1\), round the intensities down to multiples of \(1/q\), and add exactly \(1/q\) at a signed mode whose integer momentum cancels the rounded integer charge. At zero defect use one homogeneous slot. Intensities add on overlap and the old phase is retained. The extra power is \(1/q\). A tilt in the direction opposite to this mode gives it zero weight. The repaired finite center is balanced, so its first moment equals its tilted moment and is at most \(r^2 B_*\). This gives strict room for both caps when the threshold is positive (`repair_center`, `centers`). When the threshold vanishes every occupied slot has zero frequency.

Apply the existing finite-center neutral packet construction at the target particle cap. The probability of violating the frequency cap tends to zero by finite-section convergence. Project away that part, normalize, and invoke the existing diagonal argument on the moving centers. `near` proves that the discarded Hilbert norm tends to zero. No estimate uniform in the number of retained modes is required.

## The direction and stress of the escaping charge

Fix a finite retained set \(F\) of sites, keeping both signs and all homogeneous slots. First take \(h\downarrow0\) in occupation probability. Then exhaust the sites. `escaping_iff` spells out this order as nested eventual quantifiers. It does not assert convergence for an arbitrary joint choice \(F(h)\). Write
\[
 E=\sum_{i\ {\rm omitted}} h n_i\omega_i,\qquad
 J=\sum_{i\ {\rm omitted}} h n_i k_i,\qquad
 T_{ab}=\sum_{i\ {\rm omitted}} h n_i\,\frac{(p_i)_a(p_i)_b}{\omega_i},
 \qquad p_i=(\omega_i,k_i).
\]
The zero-frequency contribution is defined to be zero. `stress4` uses `none` for time and `some j` for a spatial component. Thus \(T_{00}=E\) and \(T_{0j}=J_j\) with time denoted by 0 in this display.

Every localized family with finite classical first moment satisfies \(J\to-Q\) and \(E\ge |Q|-o(1)\). For every \(\epsilon>0\), eventually and simultaneously for all components,
\[
 \left|T_{ab}-\frac{p_a p_b}{|Q|}\right|
 \le 2(E-|Q|)+\epsilon,\qquad
 p=(|Q|,-Q).
\]
The comparison matrix is zero at \(Q=0\). `excess4` proves this occupation statement. `omitted_mean` bounds the expected absolute component error by \(2(B_{\rm tail}-|Q|)+\epsilon\) for any upper bound on the omitted mean energy, including one depending on \(F,h\). `total_mean` bounds it by \(2(B-B_*)+\epsilon\) under the sole additional condition `Within ψ B`. The proofs control all finite partial sums of absolute errors.

The linear estimate follows from a deterministic inequality. Put \(d=Q/|Q|\), \(u=k/|k|\), \(e=1+d\cdot u\). Then \(|u+d|^2\le 2e\) and every component of
\[
  (u+d)\otimes(u+d)-e\,d\otimes d
\]
has absolute value at most \(2e\). Summing with weights \(h n_i\omega_i\) leaves the linear expression `linear d J` and a remainder bounded by \(2(E+d\cdot J)\). The charge limit suffices, without any energy bound or interchange of infinite sums.

`rigidity` assumes only `Localized α ψ` and `Within ψ (minimum α)`. It proves that \(T\) converges to \(p\otimes p/|Q|\) in occupation probability and absolute mean, with convergent actual expectations. The omitted energy outside any fixed cone about \(-Q\) tends to zero in the same senses. The cone test is \(1+d\cdot u\ge\delta>0\). `cost_L1` and `mean_limit` also give convergence of total cost in absolute mean and of its expectation. If only convergence of total cost in probability to \(B_*\) is known, `null_limit` and `off_limit` give the probability statements.

This is the kinetic stress of the massless dispersion relation on the specified modes. The four-vector \(p\) is null in signature \((-+++)\). An Einstein field equation with this tensor as a source, or a backreaction law, would require additional arguments.

## Sharpness on physical states

`oneWave_endpoint` uses a unit-intensity wave on one signed unit axis. It has power 1, first moment 1, charge of length 1 and exact threshold 2. There is a finite-support neutral preparation with expected cost tending to 2, vacuum orthogonality and longitudinal omitted pressure tending to 1.

`Sharp.factor_two` proves that no nonnegative coefficient smaller than 2 works uniformly in the stress estimate, even arbitrarily close to this threshold. For a unit target on the first axis, add equal intensities \(1/(2nm)\) at \((-nm,m,0)\) and \((-nm,-m,0)\). These balanced centers converge coordinatewise to the target as \(m\to\infty\). Writing \(R=\sqrt{n^2+1}\), the total energy is \(1+R/n\) and transverse pressure is \(1/(nR)\). The ratio of transverse pressure to excess energy is \(1+n/R\), tending to 2. `Sharp.beam` and `Sharp.packets` implement the strict two-sided bounds in actual localized neutral states by finite projection and diagonalization. For every \(0\le C<2\) and \(\tau>0\) the theorem gives an eventual hard frequency cap \(2<B<2+\tau\) and positive slack by which the transverse pressure exceeds both \(C(E-1)\) in occupation probability and \(C(B-2)\) in expectation. The target transverse entry is zero (`Sharp.target_zero`). This sharpness witness only needs the frequency cap.

## The chart and its normalization

On `TorusAtlas.Ball` data with finite first moment, `chart_charge` identifies \(Q=-u.{\rm charge}(d)\). Thus \(B_*=M+|u.{\rm charge}(d)|\) and the escaping momentum is \(+u.{\rm charge}(d)\). `chart_exact` equates preparation with no surcharge to `LatticeExact.Vacuum c (u.z d) (u.W d)`. `chart_stress` identifies the full null limit at minimum cost.

For any widths with \(w_i^2,w_i^{-2}\le C|k_i|\), the chart's exponential envelope gives the required first moment (`controlled_first`). In the instantaneous frame \(w_i^2=a^2|k_i|/2\), \(a=\exp(d.1)\), no extra convergence hypothesis is needed. With \(x_i^2,p_i^2\) each denoting the sum of squared sine and cosine Fourier coefficients at a site,
\[
 M = a\sum_{\rm sites}\left(a^{-3}p_i^2+\tfrac14 a |k_i|^2 x_i^2\right).
\]
`site_formula` and `matched_first` prove the equality to the free tensor quadratic expression, including both polarizations and both real phases. The frequency cost omits the homogeneous slots. The chart result uses this frequency observable and does not identify it with a full nonlinear interacting Hamiltonian.

`instant_threshold`, `instant_vacuum_iff` and `instant_stress` apply the expectation criterion directly to `ScaleTT.Frame.instant` with arbitrary positive unit and homogeneous width. The criterion concerns kinematic preparation at the stated label, without a claim that the cap is dynamically preserved.

## Verification

All 26 modules were checked incrementally with Lean 4.24.0, `-j2 --trust=0 -DwarningAsError=true`. The source-to-object dependency timestamps were checked. All 67 printed axiom reports use only `propext`, `Classical.choice` and `Quot.sound`.
