# Compact survey drift

`ADM.Quantum.Osgood.Pair.Survey.compact_drift` gives a single eventual cutoff for every point of a compact parameter set with nonzero first coordinate. Both signs of the scale are allowed, and the elapsed time can be zero.

At launch time zero and coefficient `-4/k`, the scale is `k` and the launch rate is `k⁻¹`. Compactness bounds `|t|`, `|k|`, and `|k⁻¹|` by `a`, `B`, and `R`. With `L = 2 B (1 + exp a)`, the hypotheses of `phase_bias` hold uniformly once `n > 0`, `R ≤ n⁵`, and `2 L / n ≤ π`. Its error is then at most

```
(1 + exp a) (4 R² / n⁵) + (R² / 4) ((L² + 4π) / n).
```

Both terms tend to zero. The three public theorems passed Lean with `-j2 --trust=0 -DwarningAsError=true` and report only `propext`, `Classical.choice`, and `Quot.sound`.
