# Ordered geometric measurements along both Einstein histories

Import `SliceBranchHistoryGeometry` for the full result. The namespace is
`ADM.Slice.Branch.History`.

For each detector B and time t, `query` pulls its actual physical anti-Wick
operator back to the initial neutral Hilbert space by the continuum
propagator. For a list L of queries, `word` multiplies these operators
in list order. Thus the last operator acts on the input first. Times
can be positive, negative, unequal or repeated. No intermediate
instrument or collapse rule is assumed.

## Uniform results

For any fixed finite collection of continuous bounded invariant detectors
and fixed length bound N, one small-h threshold works for every
admissible list, including all orders and query times in the common
launch interval. Let ξ be the normalized superposition of the two
localized inputs. Write R₁ and R₂ for the products of the readings on
the two respective classical paths, and P for the sharp initial split.

* `words` proves ‖word ξ − (R₁ P + R₂ (1−P)) ξ‖ → 0 for arbitrary
  complex amplitudes, with zero input interpreted as zero.
* `reorder` shows that permuting the factors changes the resulting vector
  by a norm tending to zero on the prepared plane.
* `moments` gives ⟨ξ, word ξ⟩ → p R₁ + q R₂ in the complex plane, uniformly
  for p=|z|², q=|v|² and p+q=1. The cross terms vanish in this limit.
* `geometry` specializes both comparisons to the 27 components of the
  induced spatial metric, its inverse, and the extrinsic-curvature
  reading defined by `Geometry.Kind.sample`. The common detectors use
  the calibrated launch pair. Each entry in a history may select a
  different time, point and component. The two histories may use
  independent gauges. These launches are spatially homogeneous.

The proof keeps each operator in the stated order. If all one-probe
residuals on one input are at most ε and all caps at most C ≥ 1, the
product residual is at most (C+1)^N ε. This follows by estimating the
error of the tail of the word before applying the first bounded factor.
The initial split controls normalization and transfers both estimates
to the full two-packet plane. There is no assumption that a product
of anti-Wick operators equals the anti-Wick operator of the product.

## Nonfactorization

For queries A,B, `connected_limit` gives

    ⟨AB⟩ − ⟨A⟩⟨B⟩ → p q (A₁−A₂)(B₁−B₂).

For the same shear queried at two fixed nonzero times r,t,
`nonfactorization` proves that the modulus is eventually greater than
p q speed₁² |r t|/8 when the two launches satisfy `Distinct.Separated`
and both amplitudes are nonzero. This is a correlation of a shared
classical branch choice. The limit is independent of relative phase,
so these correlations alone cannot witness coherence. The theorem
does not give a joint sequential-outcome distribution, global operator
commutativity, or a limit uniform in unbounded word length.
