# Uniform fourth vacuum moment of local Wick sums

Import `SplitLocalFour`. In `ADM.Split.LocalFour`, `fourth_bound hB` gives
one positive constant for every j and every family of radius-two blocks
on the grid W.index j, with coefficient mass at most B per site and
nonzero words of length two through ten. The operator is the sum of
the blocks evaluated at `Cloud.S j Slot`, divided by the square root of
the site count. The controlled quantity is |⟨Ω,A⁴Ω⟩|.

`weighted_fourth` allows any slot type with decidable equality, a fixed
upper degree d, nonempty words and complex site weights of modulus at
most M. Its bound is (3·9³·25³ + 1) M⁴ Cloud.cost(4d,4) B⁴.

An isolated word can be moved to the front. Disjoint support prevents
any contractions with that word, so its nonempty Wick factor forces the
vacuum expectation to vanish. The ordered contraction estimate controls
the remaining tuples. The existing four-site count then cancels the
normalization. This result concerns vacuum moments. For nonsymmetric
operators it makes no claim about the squared norm of A²Ω.
