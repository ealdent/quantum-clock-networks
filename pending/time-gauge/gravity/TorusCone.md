# Sharp energy threshold for the pure three-wave vacuum column

Import `TorusConeUpper` for the entire result in `ADM.Quantum.TorusCone`.
For \(V_\mu=H_{\mu0}\), `sharp` proves

\[
 \exists C\;\forall S,J,x,\qquad
 \left|\sum_\mu\bar x_\mu V_\mu\right|
 \le C\left(\sum_\mu E_\mu^p|x_\mu|^2\right)^{1/2}
 \quad\Longleftrightarrow\quad p>7,
\]

where \(x\) is any complex superposition of neutral occupations with
exactly three wave quanta and no shear excitations in the block of sites
\(S\) and particle ceiling \(J\). `sharp_mass` gives the same criterion for
uniform boundedness of all finite sums of \(|V_\mu|^2/E_\mu^p\) in this
sector. `sharp_family` allows cutoff-dependent frames, subject to the
common unit and matching condition below, and arbitrary positive shear
widths. These theorems concern the vacuum functional on the pure
three-wave subspace. They give no upper bound for other particle sectors,
the full interacting form, or a modified ultraviolet representation.

`TorusCone.lean` proves the lower bound at an entire cone of lattice triangles.
It concerns the actual neutral matrix in `TorusQuantum.model` with all five
homogeneous shear oscillators present and unexcited on both sides.

Fix the epoch \(r\), put \(a=e^r\), and write \(d>0\) for `Frame.unit`.
The only width condition on the wave sites in a finite block is
\(w_k^2=a^2|k|/2\), which includes `ScaleTT.Frame.instant`.
For a neutral occupation \(\mu\), the free energy used in the test is
\(E_\mu=1+\sum_{\text{wave particles}}|k|\). The **squared** test norm is
\(\sum_\mu E_\mu^p |x_\mu|^2\). Thus \(p=7\) means \(E^{7/2}\) in the norm.

## The finite-block obstruction

* `seventh_unbounded` gives unit tests \(x\) with exactly three nonzero
  wave quanta and arbitrarily large \(\operatorname{Re}\sum_\mu\bar x_\mu H_{\mu0}\)
  for every real \(p\le7\). For each requested size a finite required site
  set suffices. Every larger site set and every particle ceiling at least
  three admit such a test, uniformly in the homogeneous width and the
  nonzero background parameter.
* `form_unbounded` and `no_relative_form_bound` mix the vacuum with that
  aligned test in opposite phases. The two unit tests have identical
  component intensities. Even an arbitrary real correction depending on
  all intensities at each cutoff cannot give a uniform absolute form bound.
* `necessary` states the resulting strict condition \(p>7\) for a uniform
  vacuum functional bound on the pure three-wave sector.

## The six-dimensional cone

`mix_matrix` takes the mixed difference of the coherent cubic jet. Each
of its three arguments must appear once. It therefore excludes terms
from other occupations on the same sites. With the normalized Bargmann
weights, the mixed contraction equals \(-a/8\) times the mixed affine
kinetic and curvature coefficient. A wave \(A\) at matched width supplies
momentum \(|k| A/2\) and stiffness \(|k|^2 A/2\). For three closed cosine
legs the coefficient in `exact_matrix` is

\[
 -\tfrac14\,\mathrm{angular}(p,q,k;A,B,C)
 +\tfrac18(|p|+|q|+|k|)^2 \langle A,BC\rangle .
\]

This includes the chart correction and the kinetic term. At the
\(3,4,5\) reference triangle it equals \(-1103/100\). `cone_exists` uses
projected reference polarizations, so no continuous choice of a
polarization basis is needed. In a fixed neighborhood with the two
independent momenta scaled down by \(n>0\), the unscaled coefficient
is below \(-8n^2\). The leg frequencies divided by \(n\) lie in
\((2.5,3.5),(3.5,4.5),(4.5,5.5)\) respectively.

Each projected coherent direction has squared \(\ell^1\) norm at most
\(6a^2n/d^2\). The occupation weight is bounded by \(\sqrt6\).
`Triangle.entry` supplies a single occupied triple with
\[
 |H_{\mu0}|^2 \ge G n,\qquad G=d^6/(1296 a^4).
\]
The nonzero entry ensures neutrality. The disjoint leg bands let `recover`
reconstruct the first two momenta from the occupation, independently
of polarization and circular signs.

For integer \(n\ge1\), `select` produces
\((\lfloor\varepsilon n/2\rfloor+1)^6\) distinct physical states of
energy in \([10n,15n)\), with the same \(\varepsilon>0\) at every scale.
`band_mass` gives at least \((\varepsilon/2)^6G/15^7\) in
\(\sum_\mu |H_{\mu0}|^2/E_\mu^p\) per band. `dyadic_mass` adds \(K\)
such bounds on \(n=2^j\) for \(0\le j<K\). The normalized test is
the weighted dual vector restricted to this union.

## Upper bound including unbalanced triangles

The upper estimate uses all three-creation entries. Each occurs in
the three-direction contraction by taking sums of the sine direction
and \(\pm i\) times the cosine direction at each site. `Upper.pick_eq`
recovers one circular component with multiplier \(w_i/d\).
`Upper.quad_bound` controls the six ordered derivative terms and the
trace term for arbitrary real quadratures. No angle, frequency ratio,
or distinctness hypothesis enters here. The factorial weight is at
least one, even for repeated modes.

For frequencies \(x,y,z\), let \(F=x+y+z\).
`Upper.normalized` gives a constant \(D=D(r,d)\) independent of the
regulator and homogeneous width such that

\[
 |V_\mu|^2 \le D\,\frac{F^4}{xyz}.
\]

Arrange \(z\ge x,y\). For \(p>7\), `Upper.envelope` bounds
\[
 \frac{|V_\mu|^2}{(1+F)^p}
 \le \frac{D}{F^{p-4}xyz}
 \le D\,x^{-(p-1)/2} y^{-(p-1)/2}.
\]
Each of the remaining powers exceeds three. The two signed wavevectors
and the third sign determine the omitted vector by momentum conservation.
`Upper.recover_key` records the finite polarization and sign choices so
that every neutral occupation is counted at most once, including repeated
sites. `Upper.kernel_sum` applies the three-dimensional torus lattice sum
to the two free slots. This treats all squeezed configurations.

`Upper.uniform_mass` and `Upper.bounded` then give the uniform weighted
sum and arbitrary-superposition bounds. For any \(0<\delta<(p-7)/2\),
`Upper.tail` improves the norm estimate by \(T^{-\delta}\) with a
constant depending on \(\delta\) when every occupied basis state in the
test has \(E_\mu\ge T>0\). `Upper.uniform_tail` expresses the corresponding
vanishing limit. No endpoint decay rate at \(\delta=(p-7)/2\) is claimed.
