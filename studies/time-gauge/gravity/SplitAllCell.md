# Every fixed ordered product of normalized ADM cells

Import `SplitAllCell`. The theorem [ADM.Split.Moment.all_cells](SplitAllCell.lean) applies at every cutoff, including repeated centers and the empty product.

Let N be the side length, M = N³ the number of sites, and t = √(M/2) the site amplitude. Write H(x) for the [full normalized cell](SplitMomentCell.md) at x and K(x) for the [kinetic Wick operator](SplitPeak.md) in the unit-amplitude site representation. A tuple index is isolated when its center has no other tuple entry in its radius-four periodic overlap set. Repeated entries count as neighbors. Write r for the number of isolated indices.

For each fixed order k and finite occupation polynomials u and v there is a constant C > 0 such that

\[
\left|
 \langle u,H(x_1)\cdots H(x_k)v\rangle
 -\langle 1,K(x_1)\cdots K(x_k)1\rangle\,\langle u,v\rangle
\right|
 \le \frac{C}{N M^r}.
\]

The constant is uniform over the cutoff and all choices of centers. The products follow the displayed order.

## Where the powers come from

1. [Gather the isolated words](SplitAllCellGather.lean). Every letter of an isolated word has zero contraction with every letter in the other words. These words can be moved to the front and concatenated without contractions. The remaining words keep their relative order. The resulting estimate gains t⁻ᵈ for each isolated word of length d.
2. [Select the reference](SplitAllCellWord.lean). In the unit-site representation, keep only words of length ten. This retains the entire kinetic block and removes all curvature terms. The vacuum of any nonempty Wick word has zero mean, giving the same free-letter estimate for the reference.
3. [Obtain the factor 1/N](SplitAllCellRate.lean). When every word has length ten and no center is isolated, the [ordered vacuum comparison](SplitCloud.md) gives an error of order 1/t ≤ 1/N. In all other cases multiply the weight of each short or isolated word by N. At least one extra N then compensates the factor 1/N in the bound.
4. [Sum the coefficients](SplitAllCellMass.lean). A short word at a nonisolated center belongs to the curvature term, whose normalized coefficient mass is at most B/N. Its extra N therefore leaves a bounded mass. For an isolated center the free-letter estimate already gives mass at most B/M². Even after multiplication by N this is at most B/M. The ordered [block estimate](SplitAllCellLift.lean) multiplies these separate bounds to obtain M⁻ʳ.

This is a pointwise estimate for a fixed number of unsmeared cells. Spatial summation needs a separate bound on the number of tuples with each isolation count. The constants can grow with k and depend on both external states.
