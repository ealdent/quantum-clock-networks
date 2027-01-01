# A variance cost at every time of the neutral shear clock

Import `SlicePenalty`. The namespace is `ADM.Slice.Penalty`. The target \(R(t)\) is the Heisenberg evolution of the bounded shear meter on the translation-neutral Hilbert space under the actual interacting path. The operator \(W(t)\) is its exact derivative. A launch, a valid window, and the wave estimates are required as in `SliceSpeed`.

## Uniform threshold

`shear_floor` uses the certified speed from the launched clock and the Heisenberg commutator estimate. For all sufficiently small positive \(h\), simultaneously for \(|t|\le T\),
\[
 \|R(t)\|\le1,\qquad \|W(t)\|\le M,\qquad
 \|[R(t),W(t)]\|\ge\kappa h,\qquad
 \kappa=\frac{(\mathrm{speed}/2)^2}{2\,\mathrm{pathPrice}}>0 .
\]
The width and frame may affect \(M\) and the small-\(h\) threshold. They do not enter \(\kappa\). No constant here depends on the proposed larger Hilbert space or isometry. The launch certifies an operator norm inequality. It does not give a lower bound on the noise in each individual input state.

## Approximate and exact matching

Take a fixed isometry \(J\) of the neutral Hilbert space into an arbitrary complex Hilbert space. Write
\[
 C_A=J^*AJ,\qquad V_A=AJ-JC_A,\qquad D_A=C_{A^2}-C_A^2 .
\]
Let \(A=Y(t)\) be the dilated reading and \(B=Y'(t)\) its operator-norm rate. For the interval result, \(Y\) is self-adjoint and differentiable on the closed window, \(Y'\) is continuous there, and the readings meet the `Fits` graph and spatial-integrability conditions almost everywhere in the interior, for fixed event fields. `shear_window` proves at every time, including the endpoints,
\[
 \|V_A\|\|V_B\|+\|R-C_A\|+\|W-C_B\|
 \ \ge\ \frac{\kappa}{2M+4}h .
\]
The same bound holds with the leakage product replaced by \(\|D_A\|+\|D_B\|\). With reading error at most one, \(\|C_A\|\le 2\) suffices for the estimate. For larger error the trivial target commutator bound \(2M\) suffices. No uniform norm cap on the dilation was assumed.

When \(C_{Y(t)}=R(t)\) throughout the window, derivative uniqueness gives \(C_B=W(t)\), and
\[
 \|D_A\|\|D_B\|\ge \kappa^2 h^2/4 .
\]
Neither intrinsic variance can vanish at a single time of such an exact realization. An approximate model cannot make all three terms in the first inequality \(o(h)\), even along times chosen separately at each \(h\).

## Sparse matching

`Floor.sparse` requires only pointwise differentiability, self-adjointness, a metric fit and exact matching on an arbitrary test set \(S\) in the window. It proves rate matching and the same variance product outside a countable subset of \(S\). Derivatives are determined by values on \(S\) at its accumulation points, and the isolated points form a countable set. The other possible exceptions come from `Fits.countable`. No measurability of \(S\) is needed. `shear_exclusion` makes this concrete for the neutral meter. Any exact matching set on which the variance product is strictly below threshold everywhere is at most countable. `Floor.sparse_approx` gives the two approximate inequalities simultaneously for all isometries outside a common countable exceptional set.

These statements allow noisy dilations. They do not treat unbounded external readings, time-varying embeddings, or weak derivatives. At fixed frame and width the constants are uniform in time for each sufficiently small \(h\). The inequalities alone impose no \(h\)-independent positive noise floor.
