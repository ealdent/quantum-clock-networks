# What six characteristic bands determine

Import `SliceEndpointReconstruct` in `ADM.Slice.Endpoint`.
Fix a smooth family of frames on compact labels, a common jet \(z=(y,J)\)
and a reference label \(\xi_0\). The reference time form must be positive
on every chosen normal at \(z\). The normals themselves can differ.

`SixBands D H hz ξ₀ hr` says that the rate and both characteristic
endpoints lie in `D.sharp` for each of the six `Cone.ray i j`, \(i\le j\).
By `sixBands_iff D H hz ξ₀ hr`, this holds exactly when every continuous
reading constant on the fibers of
\(\xi\mapsto(g_\xi(y),n_\xi(z))\) is sharp. A sharp reading preserves
multiplication with every continuous test. The theorem permits the
readout to distinguish additional data beyond these geometric labels.

The sum and difference of the two endpoints, together with the rate,
recover the tangential normal coordinate and inverse-metric reading in
each direction. The three diagonal directions recover the spatial
projection of the normal. The reference splitting then recovers the
normal, and polarization plus the frame axioms recover the ambient
metric. Conversely, the ambient metric determines the induced inverse,
so equal pairs give equal bands. This is `geometry_six_iff`.

`normal_of_metric` shows that a covector positive on both unit normals
fixes the remaining orientation ambiguity for equal metrics. Thus
`sixBands_iff_metric` needs only constancy on fibers of the metric at
the event. In particular `sixBands_change_jet` allows a different
admissible jet or positive reference there, and `sharp_all_directions`
gives the band conclusion for every nonzero covector.

`sixBands_iff_family` extends this characterization to any collection of
jets, with a separate reference at each. `sharp_eq_top_of_sixBands` and
`sharp_eq_top_of_band_events` give the entire continuous algebra when
one event, or a collection of events, distinguishes all labels. The proof
uses the compact-image version of Stone–Weierstrass. It does not assume
a finite outcome set or mutual commutation of the effects.
