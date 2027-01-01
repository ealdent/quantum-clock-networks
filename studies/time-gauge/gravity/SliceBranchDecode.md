# One real outcome for two calibrated launches

`ADM.Slice.Branch.first` reports the first launch for a nonnegative raw outcome and the second for a negative one. The reading `scale` passes twice the outcome minus the selected sign to the nearest shear indication on that launch's closed interval. Hence even an out-of-range outcome gives an allowed scale time. The report `properTime` uses the change of the expansion stamp at that decoded scale. By `report_first` and `report_second` it equals the selected trajectory's signed proper time for **every** normalized gauge. All three output maps are measurable and require only the raw outcome and the two fixed calibration tables.

For the two ideal outputs \(\lambda_i(t)=(\sigma_i+\mathrm{pointer}_i(t))/2\) with signs \(+1,-1\), the pointer bound places the bands in \([3/8,5/8]\) and \([-5/8,-3/8]\). Write \(v_i>0\) for `Motion.Readout.speed` on branch \(i\). After the correct sign decision, `branchScale_bound` gives
\[
 v_i |\widehat t-t|\le 4|\mathrm{raw}-\lambda_i(t)|.
\]
Undoing the gain and selecting a nearest indication each contribute a factor two. Since \(|c|\,|\Delta\tau|\le(524/125)|\Delta t|\), `calibrate` takes
\[
 d=\min\{\eta,125|c|\eta/524\},\qquad
 \alpha=\min\{3/8,v_1d/4,v_2d/4\}.
\]
Absolute raw error strictly below \(\alpha\) guarantees the correct branch and errors strictly below \(\eta\) in both reports, uniformly over each calibration interval and independently of the gauge.

This is a deterministic implication. For the actual joint meter, `Branch.strong` establishes the two target bands for distinct initial kicks on a common, possibly shorter interval, under its localization and propagation hypotheses. Probability estimates for a chosen measurement require applying that additional result.
