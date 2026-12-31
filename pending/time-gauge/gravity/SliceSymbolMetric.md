# The detector as an integrated spatial metric

Import `SliceSymbolMetric`. All new declarations are in `ADM.Slice.SymbolMetric`.

There is no mismatch between the two clips. For every real x,
`single_ratio` proves
\[
  \operatorname{single}_1(a^{-1}x)=a^{-1}\operatorname{single}_a(x).
\]
This follows from the common argument \(x^2/a^2\) of their radial factor,
including the full transition and saturation regions. It does not require
that a label be small, square summable, or the center of any packet.

For a window w and positive h, the shared input of `same_point β ρ w hh j t z` is

\[
 d=\texttt{Clock.point}\,β\,ρ\,w\,t\,(\sqrt h\,z)
   =\texttt{Clip.data}\,β\,ρ\,w.\mathrm{pos}\,\sqrt h\,
       (\texttt{Clip.time}\,s\,a\,(s+t))\,z .
\]

It is inside the chart. The physical Hamiltonian symbol is \((-4/c)H(d)\)
and the dilated meter symbol is
\[
 f_j(z)=\frac1a
  \frac{\operatorname{avg}\langle B_j,q(d)\rangle}
       {\operatorname{avg}\langle I,q(d)\rangle/3}.
\]
`raw_reading` takes any real dilation and any scale in the window.
`reading_eq` uses the argument in the actual clock symbol.
`meter_eq β ρ w j h t` identifies the exact physical anti-Wick operator of
this f with `Motion.Readout.meter a ρ j h`. The function is continuous, bounded
by one, and invariant at each label under all three translation actions
(`symbol_invariant`, `reading_turn`). `shift_scale` gives direct invariance for
any translation and nonzero constant rescaling of the metric tensor.

`block` selects the nine spatial coefficients of an ambient line element at
one time. `read_eq` identifies the corresponding explicit iterated integral
ratio with the atlas reading. `ambient_read` gives this formula for every label,
for any supplied gauge. The denominator is exactly the positive exponential
in `normalization`. This is a slice identity. Keeping a label fixed and varying
the scale does not by itself yield an Einstein evolution.

`atPoint_injective` follows from extensionality of smooth periodic fields.
`q_eq_on_box` and `q_of_box` require agreement only on the fundamental cell.
`block_iff` and `q_eq_of_ambient` allow different gauges, atlases and times.
On the two chart balls, `q_iff` and `chart_of_ambient` recover the scale and
all clipped position coordinates. The wave part uses `Atlas.q_amplitude` and
strict positivity of every Fourier envelope weight. This does not recover
momenta or distinguish raw labels that are identified by clipping.
