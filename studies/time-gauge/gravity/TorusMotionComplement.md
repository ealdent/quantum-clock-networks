# Flat complement and transverse projection

[TorusMotionComplement.lean](TorusMotionComplement.lean) imports only
`TorusMotionBase`. All statements are in `ADM.Quantum.Motion`.

For a complementary tensor \(A\), let \(S=\delta:A\) and
\(D=\operatorname{div} A\). Write \(A=f\delta+\mathcal L_Y\delta\) with
centred \(Y\) by `flat_surjective`. The flat flux formula and integration by
parts give
\[
 M(A)^2=\langle f S\rangle-2\langle Y\cdot D\rangle.
\]
By `flat_strong` and vector Poincaré,
\(L(f)^2+2W(Y)^2\le M(A)^2\). Nonnegativity of the two squares
\(L(S-f)^2\) and \(2W(Y+D)^2\) now gives `M_complement_sq`,
\[
 M(A)^2\le L(S)^2+2 W(D)^2.
\]
Thus `M_complement` can take the absolute constant 2.

If \(A=B-rV\) and \(V\) is flat TT, `M_shifted_sq` gives the exact
orthogonal split \(M(B)^2=M(A)^2+(|r|M(V))^2\). The trace and divergence
are unchanged, so `M_projection` and `M_shifted` give
\[
 |r|M(V)\le M(B)\le 2\big(L(\delta:B)+W(\operatorname{div}B)+|r|M(V)\big).
\]
For a fixed free tensor, `M_shifted_sub hb' hb hv` replaces \(B,r\) by
\(B'-B,r'-r\). In the atlas take \(B=\mathrm{waveP}(u,d)\),
\(V=\mathrm{freeP}(d)\), \(r=\exp(-2d_1)\) using `waveP_complement hd` and
`freeP_free d`. Only equality of the free tensors is needed for the difference.

`M_le_G_of_avg` applies vector Poincaré to every row. For `M_waveQ_le_G`,
testing the weak Fourier expansion against each constant matrix unit
shows that the mean vanishes. The estimates use the flat trace. A variable
trace requires separate control of the coefficient error.
