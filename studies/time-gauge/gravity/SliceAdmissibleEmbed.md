# Embedded torus lifts

Import `SliceAdmissibleEmbed`. The declarations are in `ADM.Slice.LocalAction.Torus`.

The class `EU F δ` consists of the smooth equivariant lifts in `U F δ` satisfying
`Lower A`. This requires some c > 0 with
\(c\|x-y\|\leq\|A(x)-A(y)\|\) for all x,y on the cover. It is a quantitative
sufficient condition for embeddedness. No converse for all embeddings is assumed.

* `EU.lipschitz` bounds the derivative on a compact box and uses equivariance
  to extend the bound to the cover. Together with `Lower.anti` this gives
  `EU.closedEmbedding`.
* `EU.deck_iff` detects each integer triple of translations exactly, including
  negative powers. `EU.descend` is the actual map from `SpatialTorus` to
  `Ambient δ`. The image of a saturated set is saturated, so closedness
  descends through the quotient topology. `EU.quotient_closedEmbedding`
  gives a closed topological embedding of the quotient.
* `lower_add_estimate` bounds the lower constant for A+B by c−K from below
  when the operator norm of DB is at most K. In `EU.deform_stays`, smooth
  periodic lapse and shift produce a periodic smooth velocity. A sufficiently
  short straight step preserves the lower bound and the common jet patch.
  `EU.stays` and `EU.stays_one` specialize this to normal tests.
* `EU.ripples` uses the derivative bound
  \(5(\|U\|+\|W\|)/4\) for the increment, independent of the frequency and
  center. `EU.approach` therefore realizes the first nearby slope exactly and
  approaches the second at distinct points on a sequence of embedded surfaces.
  The prescribed slopes vary independently in a neighborhood of the original pair.
* `horizontal_lower` has constant 1. `EU.band_horizontal`, `EU.band_stays`
  and `EU.band_approach` apply to the Einstein family at every interior
  horizontal slice \(|t|<a\) of the given window.

The result concerns admissibility and separation of test surfaces. It does
not require a global evolution of a chosen lapse or shift.
