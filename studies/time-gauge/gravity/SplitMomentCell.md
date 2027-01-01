# Matrix estimates for two and four regulated ADM cells

Import `SplitMomentCell` and open `ADM.Split.Moment`. Write N for the side length, M = N³ for the number of sites, and t = √(M/2). The operator H(x) defined by [cell](SplitMomentCellBase.lean) is the original lattice Wick quantization of the unsmeared kinetic plus curvature density at site x, multiplied by t⁻¹⁰. The lapse and the spatial average enter only when summing cells.

For any fixed pair u, v of finite Fourier occupation polynomials, the following estimates hold at every cutoff. The constants are uniform in all center labels. V is the strictly positive unit-amplitude kinetic variance from [SplitPeak](SplitPeak.md).

* [second_cells](SplitMomentCell.lean) bounds the difference between ⟨u,H(x)H(y)v⟩ and δₓᵧ V ⟨u,v⟩ by C/N. For y outside the radius-four periodic overlap set of x, the absolute value of the entire matrix element is at most C/M².
* [fourth_cells](SplitMomentCellFour.lean) bounds the absolute value of ⟨u,H(x)H(y)H(z)H(w)v⟩ by a constant C′. If any one center has the other three outside its overlap set, the bound improves to C′/M². The statement keeps the displayed order and allows repeated centers.

## Proof

[Rescaling](SplitMomentCellScale.lean) replaces a word of length r by the corresponding normalized word with coefficient multiplied by tʳ⁻¹⁰. Every nonzero kinetic word has length ten and stays at the central site. Curvature words have length at most eight and use only sites within two grid steps in each coordinate.

[Coefficient estimates](SplitMomentCellMass.lean) use the absolute masses in [SplitCost](SplitCost.md). The kinetic mass stays bounded. The curvature mass grows at most as N² before normalization, so the remaining t⁻² gives a bound proportional to 1/N. An isolated word gains a further factor t⁻ʳ from the external-state estimate. This cancels its entire tʳ and leaves at most a constant times N² t⁻¹⁰, bounded here by a constant times M⁻².

[Block estimates](SplitMomentCellLift.lean) apply the triangle inequality to finite weighted sums, including the difference of two representations with the same coefficients. The [pair calculation](SplitMomentCellPair.lean) uses [the vacuum comparison](SplitCloud.md) on the kinetic factors. At different sites there is no cross-contraction and a nonempty Wick word has vacuum mean zero. At the same site the scalar is V. Every remaining two-cell term contains at least one suppressed curvature factor.

These statements concern bounded numbers of unsmeared cells on fixed external tests. Passing to a growing spatial sum requires separate counting of the overlap configurations.
