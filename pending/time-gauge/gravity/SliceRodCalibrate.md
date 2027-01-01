# Reading stripe amplitude and signed time together

Import `SliceRodCalibrateCompact`. The namespace is `ADM.Slice.Rod.StripeClock`. The two endpoint theorems are `self_calibration` and `uniform_self_calibration`.

## Why a second reading works

Use the full transverse differences \(X,K\) and the normalized gravitational origin \(D(y)=1+\kappa(K(y)-\langle K\rangle)\) from `SliceRodStripe`. Both channels use this same density and compare the same offsets \(0,\pi e_0\). Write \(\Delta F(y)=F(y)-F(y+\pi e_0)\). The first channel averages the free momentum difference, the second the oriented scale-free metric difference,
\[
 A=g_K\langle D\,\Delta K\rangle=g_K\kappa\langle K\,\Delta K\rangle,\qquad
 B=g_X H\langle D\,\Delta X\rangle=g_X H\kappa\langle K\,\Delta X\rangle.
\]
Here \(g_K,g_X>0\) are fixed gains bringing both signals into \([-1,1]\). The detector definitions use the frame, width, chart and window, without the unknown amplitude or observation time. `kProbe_eq`, `kMeter_label` and `sensor_label` verify the formulas on the clipped symbols and their evaluations along eligible paths.

For a family \(\Gamma(b,t)\) launched at amplitude \(b\), let \(C(b,t)=(A,B)\). Put \(a_K=g_K\kappa(2He^{3s})^2>0\). At launch \(C(b,0)=(a_K b^2,0)\). At the nominal nonzero launch \(p\), `launch_columns` gives
\[
 C_b(p,0)=(2a_Kp,0),\quad (C_t(p,0))_2=
 16g_X\kappa H^2e^{3s}\,\mathrm{factor}(p)\,\mathrm{mass}(p)>0.
\]
No value of \(\partial_t A\) is needed. `decoder` proves existence of a globally Lipschitz map \(D_*\) agreeing with the inverse on a neighborhood of the nominal record. It uses the strict derivative bound and extends the inverse one real coordinate at a time. The table reports the absolute value of the first component and keeps the time sign.

## One finite measurement

At positive quantum scale \(h\), `measurement` bins the pair \((A,B)\) on the **same** Husimi label scaled by \(\sqrt h\). The response has \((\lfloor 2/h\rfloor+1)^2\) possible outcomes. Each effect is the physical anti-Wick quantization of the corresponding invariant cell indicator. `Joint.povm` and `Joint.born` give positivity, normalization and the exact Born sum. `operator_accuracy` bounds each raw marginal first moment within \(h\) in operator norm of its respective physical operator. This construction needs no commutation assumption on the separately quantized observables.

For raw representatives fed into \(D_*\), `Joint.bad_iff` identifies failure with either absolute launch magnitude or signed time error reaching the tolerance \(\eta\). If the decoder constant is \(L\), choose \(r>0\) with \(2Lr<\eta\). At \(h\le r\), `Joint.risk_bound` proves for every unit input
\[
 r^2\,\Pr(\text{failure}) \le
  \mathbb E_{\mathrm{Husimi}}\big[(A-A_*)^2+(B-B_*)^2\big]
\]
for a calibrated target \((A_*,B_*)\). The expectation uses symbol squares. `Joint.variance_limit` gets the two limits from propagation applied to each detector and its symbol square.

## Quantifiers and scope

Assume a known family with joint \(C^1\) regularity at \((p,0)\), \(0<|p|\le 1/40000\), nearby stripe initial conditions and smooth Hamiltonian `Segment` developments on a common time window with their individual `Speed` bounds. The chart supplies `LocalBounds`. Existence and regularity of the developments are inputs. The decoder depends on this calibration family and nominal neighborhood, with no need to know the actual launch \(b\).

* `self_calibration` supplies one decoder and a common \(0<R<|p|\). At every fixed \(|b-p|\le R\), the joint error tends uniformly to zero over \(|t|\le R\) for **every** localized input family at that launch. Initialized families exist, and `Corresponds` gives the same physical propagation.
* `uniform_self_calibration` gives a possibly smaller common interval and **one choice** of initialized families with joint error tending uniformly to zero over both \(b,t\). At each \(h\), the family ranges over finitely many charge-projected preparations. `Joint.uniformize` takes successively finer nets of launches and a common diagonal schedule. A launch can use its nearby net representative because the launch label is continuous and the probability threshold absorbs the approximation. The source selects the preparation, while the measurement and its two-number decoding table are identical across the menu. No uniform rate over arbitrary unrelated choices of localized families is asserted.

These are local results on one nonzero branch. They make no inference of the sign of the launch from its absolute magnitude, no global inversion claim and no exact finite-resolution identification claim.

Lean replay uses prefix `SliceRodCalibrate` with suffixes `Power`, `Inverse`, `Decoder`, `Joint`, `Variance`, `Risk`, `Uniform`, then the unsuffixed module, `Menus`, `Moments`, `Compact`. The only preexisting imports are `SliceRodStripe` and `SliceMeshGrid`.
