# Axial tensor symbols at the Nyquist edge

Import `SplitNyquist` and open `ADM.Split.Dispersion`. For \(h=2\pi/N\) and \(\theta=kh\), write

\[
 s_1=\sin(\theta)/h,\qquad
 s_2=\sin(2\theta)/(2h),\qquad
 r=2\sin(\theta/2)/h.
\]

The squared frequencies are \(4s_1^2-3s_1s_2\) and \(4r^2-3s_1s_2\) by `oldSq_symbol` and `newSq_symbol`. Only the pure second difference changes. The correction is exactly \(16\sin^4(\theta/2)/h^2\), between zero and \(h^2 k^4\). Both symbols converge to \(k^2\) for every fixed real frequency by `oldSq_mesh` and `newSq_mesh`.

For \(|kh|\le\pi\), put \(d=\min(|k|,\pi/h-|k|)\). The uniform estimates `oldSq_bounds` and `newSq_bounds` give

\[
 \frac4{\pi^2}d^2\le\mathrm{oldSq}\le 7d^2,
 \qquad
 \frac4{\pi^2}k^2\le\mathrm{newSq}\le \frac{35}8 k^2.
\]

The first bound follows by reflecting the sine into the inner half of the band. The second uses the half-angle sine throughout. Bounded old squared frequency forces bounded distance to the origin or a band edge. The changed symbol forces bounded axial frequency.

On the actual sequence \(N=\mathrm{W.index}(j)+1=2j+21\), fix a natural number \(m\) and set \(k_j=j+10-m\). Then \(k_j h=\pi-(m+1/2)h\) exactly. Along these diverging integer frequencies, `edge_comparison` proves that the old squared frequency tends to \(7(m+1/2)^2\) while the changed one tends to infinity. In fact \(h^2\mathrm{newSq}\to16\) by `newSq_edge_scaled`. The symbols are even.

These results compare the axial scalar symbols. They do not assert stability of other lattice directions, polarizations, or the full constrained evolution.
