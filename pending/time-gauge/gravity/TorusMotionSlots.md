# Wave readings from the excess energy

Import `TorusMotionSlots` for `ADM.Quantum.Motion.slot_bounds`. Its conclusion matches the slot hypothesis of `wave_bounds`. Import `TorusMotionSlotsSeries` for the simultaneous estimate `Absorbed.series`.

Let \(E\) be the excess over the homogeneous data, \(K>0\) an absorption constant and \(r\) the log scale. For every nonzero standing TT label \(i\), write \(k_i\ge1\) for the spatial frequency. The physical free coefficients \(q_i,p_i\) include the atlas envelope \(b_i>0\). The two real quadratures and both polarizations are included. The test tensor has normalized \(L^2\) norm one and gradient norm \(k_i\). The complementary correction drops out of its pairing with the actual momentum. Thus

\[
 |k_i q_i|\le K\sqrt E,
 \qquad e^{-2r}|p_i|\le K(1+k_i)\sqrt E .
\]

On \(|r-s|\le a\), squaring and dividing by \(b_i^2\) gives the chart slot estimate, with the constant allowed to depend on \(i\). The summed version avoids this division. Test the weak momentum estimate on the smooth mean-free TT field with coefficients \(p_i/k_i^2\). Its pairing with the shifted momentum wave is exactly \(e^{-2r}\) times its squared gradient norm. Poincaré and Parseval give

\[
 \sum_i k_i^2 q_i^2 \le K^2 E,
 \qquad e^{-4r}\sum_i p_i^2/k_i^2\le 4K^2 E .
\]

These are actual summable series over the infinite atlas. They control position in the homogeneous first-order Sobolev norm and momentum in its dual. They require `Absorbed` and membership in the chart ball. No unweighted momentum bound or conservation in time follows here. Both files passed individual strict Lean checks with only the standard three axioms.
