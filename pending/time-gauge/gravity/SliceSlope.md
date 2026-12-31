# Independent slopes on periodic time graphs

Import `SliceSlopeFrame` and open `ADM.Slice`. For `h : SlopeSeparated x y`,
`obtain ⟨k, hk⟩ := h` supplies a coordinate with `Real.cos (x k - y k) ≠ 1`.
`slopeSeparated_iff` identifies this with distinct points modulo the period lattice.

For fixed first time `t`, put `F := slopeTime x y k t (s, p, q)`. With
\(A=(1-\cos(z_k-y_k))/(1-\cos(x_k-y_k))\) and \(M=3A^2-2A^3\), this is
\[
 M\bigl(t+\textstyle\sum_i p_i\sin(z_i-x_i)\bigr)
 +(1-M)\bigl(s+\textstyle\sum_i q_i\sin(z_i-y_i)\bigr).
\]
The mask has zero differential at both points. `slopeTime_realizes hk t (s,p,q)`
gives smoothness, coordinate periodicity, times and both dot-product derivatives.
Its `jet_left` and `jet_right` lemmas give the full immersion jets of `slopeGraph F`.
`slopeTime_joint` and `slopeTime_jet_joint` give joint smoothness in parameters
and space. `slopeTime_zero` recovers the constant graph.

* `slopeTime_test` retains any graph test holding near `(t,0,0)`.
  `slopeTime_open_test` takes openness of its parameter preimage and the constant test.
* `slopeTime_mem_compact` handles any compact label set and open jet condition.
  `slopeTime_frame` specializes to the closed box `[0,2π]³`.
* `slopeTime_frame_realizes h ht` takes horizontal jet membership at all labels
  (`fun w => (t,w)` is definitionally `horizontal t`). For every nearby `s`,
  then every nearby pair `(p,q)` about zero, it supplies one realizing graph in
  the frame domain on the box and at both lifts. The neighborhood may shrink
  as the points coalesce. No periodicity of the frame is assumed.
