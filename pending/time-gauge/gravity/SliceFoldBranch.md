# Finite branches under positive-energy propagation

Import `SliceFoldBranchLoss` for the entire suite, or `SliceFoldBranch` through conditional probabilities. Names are in `ADM.Slice.Fold`.

## What agrees exactly

For any bounded operator \(A\) on the line, the matrix elements between right-moving vectors at the same time equal those of the compressed operator on the Hardy space. This is `one_read`. It concerns compression of an observable itself. Compressing a branch operator before forming its squared norm can lose probability.

## Finite words

`Word.start` is the empty prefix. `p.wait t` appends a translation, and `p.apply A` appends a fixed bounded multiplication, specified by a bounded operator with its almost-everywhere action in `Mult`. This includes measurable indicator functions. Three realizations share the same order.

* `original` uses ordinary translations on the full line.
* `full` uses the \(|P|\) flow and the unmodified multipliers.
* `hardy` uses positive-frequency translations and compresses each multiplier.

Write \(B_n=W(0,n)\), \(J=\mathtt{Hardy.embed}\), and \(P_+=JJ^*\). For every fixed word \(w\), `boosted` gives
\[
 w_{\rm orig} B_n x=e^{-in\,\mathrm{elapsed}(w)}B_n w_{\rm orig}x.
\]
Thus the reference norm is independent of the carrier. `lost_eq` identifies the norm of the negative-frequency component of the boosted reference at any prefix with the norm of the ordinary prefix's Fourier tail below \(-n\).

`comparison_bound` bounds both implementation errors relative to that same boosted reference. The initial budget is \(\|Jv-B_nx\|\). A waiting interval adds twice the incoming tail norm. A multiplier multiplies the budget by its operator norm and adds the outgoing tail norm. This gives a finite-carrier estimate. Since each prefix is fixed, the tails vanish. `comparison` gives norm convergence for both errors and the difference between implementations. `lifted` and `normalized` specialize to `Hardy.lift` and `Hardy.packet`.

## Operational scope

`Word.Valid` requires every branch multiplier to be a contraction. `Valid.weights` gives probabilities between zero and one for unit input. `packet_weights` proves success probability convergence to \(\|w_{\rm orig}x\|^2\) on a normalized preparation. `conditional` gives the ratio of continued and prefix weights whenever the reference prefix has nonzero probability. `active` guarantees nonzero denominators eventually.

`branch_split` and `family_split` identify the exact missing probability of compressing a complete finite measurement with the squared norms of the rejected components. Treat this as a failure outcome. `family_loss` and `family_conditional_loss` prove that its probability vanishes after any fixed prefix, conditionally when the reference prefix has positive probability. The estimates are for fixed words and inputs. They give no uniform control when a branch grows in length, the multipliers change with the boost, or conditioning is on a vanishing-probability event.
