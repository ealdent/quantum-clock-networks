# The limiting normal has no nonzero polynomial input in its operator domain

Import `SplitNormal`. For every smooth real lapse `f ≠ 0` and every nonzero finite occupation polynomial `v`, `ADM.Split.W.normal_unbounded` proves

```lean
¬ Wave.BoundedColumn (W.form (SplitADM.normal f)) v
```

Thus there is no real constant D such that |B(u,v)|² ≤ D ⟨u,u⟩ for every polynomial test u, where B is the limiting normal form and the inner product is the factorial Gram product. A Hilbert vector representing this column would give that bound by Cauchy–Schwarz. This rules out even the vacuum and every nonzero vector in the finite polynomial test space.

## Proof

* [The external symbol](SplitNormalExternal.lean) identifies the periodic synthesis in `W.external` with the same finite Hartley sum used by `Domain.config`. Consequently the actual limit `W.form (normal f)` encodes `normalData f` at `Cube.scale`.
* [The tenth-moment test](SplitWickDomain.md) shows that a bounded column on a nonzero polynomial input would force avg(f uₙ¹⁰) → 0 for every escaping packet. Polarization recovers avg(f g) = 0 whenever two escaping carriers have squares adding to one and still escape after multiplication by g.
* [The carriers](SplitNormalCarrier.lean) are cos(nx₀) and sin(nx₀). Write H(j) for the tensor Hartley wave with the two transverse frequencies fixed and first frequency j. For g = H(k), the two products are (H(k+n) + H(k−n))/2 and (H(n−k) − H(−n−k))/2. Each frequency map is injective in n. This also covers the unmultiplied carriers by taking g = 1.
* [Completeness](SplitNormalHartley.lean) recovers sine waves of arbitrary phase one coordinate at a time from the two signed Hartley factors. Their sum and difference give twice the cosine and sine of that coordinate. The addition formula then extends the phase. The constant is the zero-frequency wave. The existing [density theorem](TorusAtlasProjectDensity.lean) gives f = 0 from these vanishing averages.
* [The conclusion](SplitNormal.lean) first holds for every form encoding these finite wave symbols. Specializing to the actual limiting form requires no additional hypothesis.

The obstruction concerns this representation and its prescribed limiting matrix elements. It leaves open domains supported entirely on infinite occupation superpositions, other inner products, and changes to the limiting prescription.
