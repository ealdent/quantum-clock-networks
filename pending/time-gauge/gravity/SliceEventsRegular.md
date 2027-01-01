# Weak continuity of local readouts from the action

Import `SliceEventsRegular` in `ADM.Slice.Events`. For a site \(x\) and event \(p=A(x)\), let \(K\) be the plateau generator in the chosen pulse pair, \(M_v(A)=\mu(A(x))v\), and \(C_v(A)=v\). The constant section belongs to the same domain, since two allowed affine marks with time covector and centers separated by unit time differ by \(C_v\).

For nonzero \(h\), `Acts.read_inner` proves
\[
\langle w,D(p)[N_\mu(jA(x))]v\rangle =
(-ih)^{-1}
\big(\langle w,(KM_v)(A)\rangle -
\mu(p)\langle w,(KC_v)(A)\rangle\big).
\]
At each evaluation the centered input is \(M_v-\mu(p)C_v\). Its value is zero, so the correction contributes zero. The coefficient is fixed when acting on that input. No product rule for an event-dependent multiplier inside the domain is assumed.

`Acts.weak_event` asks only that these two output matrix elements be continuous at the unshifted surface along constant translations \(A+d\) and that these translations remain admissible locally. The compact torus supplies a uniform patch margin and translations preserve all pairwise distances, as shown by `shifts_U` and `shifts_EU`.

`Marks.Weak` packages weak continuity under these translations for the plateau outputs on affine marks at covector index zero. `Marks.weak_U` and `Marks.weak_EU` then give weak continuity in spacetime at \(A(x)\) for **every** fixed slope in a neighborhood of \(A'(x)\), using existing admissible perturbations to realize the slopes. `Marks.weak_horizontal` and `Marks.weak_horizontal_U` restrict this to spatial displacement on a horizontal slice.

`weak_joint` and `weak_frozen` also allow joint jet variation or a frozen normal symbol by contractivity of each positive normalized readout. No continuity of \(D\) or of the correction is assumed. Regularity of the specified output sections is an explicit input. This does not imply continuity of the full readout on every continuous symbol.
