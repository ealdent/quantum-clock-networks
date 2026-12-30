# Global identification of the edge transfer

In `ADM.Quantum.Osgood.Pair.Edge`, `global_identify` uses three rays at each
multiplier 1, 2, √2 and 2√2. For nonzero signed frequencies, all twelve
readings agree exactly when the frequencies and ordered endpoints agree
or both transfers have zero duration. There is no bound on either angle.

`identify_of_cc_ne_zero` needs only 1 and 2 when `cc l y u ≠ 0`. Comparing
the lower-left entries determines the cosine up to sign, including at
cosine zero. The squared sines then agree. The positive gap
`cos(angle) * aa(k) − aa(2k)` fixes the second sign and the endpoint
difference. The magnitude of `cc` fixes the endpoint sum. The remaining
nonzero sine term in `aa(k)` recovers the signed frequency. Simultaneous
resonance at 1 and √2 would give integers satisfying m² = 2n², so descent
forces both angles to vanish.

`two_harmonics_counterexample` compares (π, −log 2, 0) with
(2π, −2 log 2, −log 2). Their fundamental angles are π and 4π. Both
durations are nonzero, yet the readings agree at 1 and 2. This establishes
failure of that pair alone. It leaves minimality of the four multipliers open.

Both files compiled serially with Lean 4.24.0, `-j2 --trust=0 -DwarningAsError=true`.
The three public theorems report only `propext`, `Classical.choice` and `Quot.sound`.
