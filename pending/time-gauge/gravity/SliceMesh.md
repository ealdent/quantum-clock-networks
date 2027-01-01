# Finite decoding from the normalized shear

Import `SliceMesh`. All names below are in `ADM.Slice.Mesh`.

* `uniform hT hδ : Grid T δ` has exactly \(\lfloor 2T/\delta\rfloor+1\) cells. The index is \(\lfloor(z+T)/\delta\rfloor\) clipped to valid indices. Each value is \(-T+i\delta\), so the error on \([-T,T]\) is at most \(\delta\). `Grid.measurable`, `Grid.bound` and `Grid.error` hold for every grid.
* `Grid.sample` on a `Grid (2*T) δ` bins the compact family index \(\max(-2T,\min(2T,\eta))\). `sample_measurable`, `sample_mem` and `sample_error` apply on the full real line, including the two tails.
* `shear_ae q ψ` certifies that `symbol q` is the real multiplier of `Family.shear q 0`. Strict monotonicity of the pointer makes the existing closest-value decoder globally monotone by `decode_mono`. The finite map `g.report q` from a real measured value to a bin is measurable. `g.tag q = g.report q ∘ symbol q` and `g.tag_eq q η` give exactly the same bin as applying `g.cell` to `Family.cut T η`.
* `g.accurate q ht hd hη` gives error at most \(2\delta\) if \(|t|\le T/4\), \(\delta\le T/4\), and \(|\eta-t|\le\delta\). The inner interval matters because the window equals the identity only where \(|\eta|\le T/2\). `g.report_error q η y` gives error from the cut label at most \(\delta+2|y-\mathrm{symbol}(\eta)|/v\), with \(v\) the positive launch speed.

These are deterministic statements. They leave the probability of localization to the state preparation and measurement argument.
