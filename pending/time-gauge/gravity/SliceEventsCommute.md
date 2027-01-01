# Commutation of local metric readings at two events

Import `SliceEventsCommute`, namespace `ADM.Slice.Events`.

For a common jet \(z=(p,L)\), `LocalAt F z f` means that the continuous real function \(f\) on the compact label space is constant on the fibers of
\[
  \xi\longmapsto (g_\xi(p),n_\xi(z)).
\]
The sign of the normal is part of this data. `SharpAt D F z` requires these functions to belong to the multiplicative domain of the readout \(D\).

`commute H hz hw hs ht hc hf hg` gives commutation of the two operator readings of any such \(f,g\). The input \(hc\) is commutation of all scalar normal readings for independently varied slopes near the two specified slopes. Each readout must be fixed during changes of slope at its event. The two readouts can differ. `commute_iterated` even permits distinct smooth families and a second neighborhood depending on the first slope and covector.

## Why no nearby sharpness assumption is needed

Fix one operator \(B\). The sharp functions whose readings commute with \(B\) form a norm-closed real unital subalgebra by multiplicativity and norm continuity. By Stone–Weierstrass on its compact evaluation image, a continuous function constant on its fibers already belongs to that subalgebra. This is `central_closed` and `closed_fibers`.

At the base slope, both the scalar normal and its first fixed-event slope derivatives are local. Indeed
\[
 D_L n[W]=L\,\mathrm{up}(-g(n,W\,\cdot)).
\]
The right side depends only on the given ambient metric, normal and slope. Differentiating the neighborhood commutation identity in operator norm therefore puts all these first derivatives into the same closed subalgebra. The uniform derivative theorem for a compact smooth family justifies differentiation through the readout.

If two labels agree on those functions, their signed normals first agree. Taking \(W=n\otimes\ell\) then recovers \(L\,\mathrm{up}(\ell)\), so equality gives identical inverse spatial forms and hence identical ambient metrics. This proves `metric_normal` and `commute_fixed`. Applying the latter successively to the two events proves the claim. No commutation at other event pairs, evolution regularity or global injectivity of the metric labels is assumed.
