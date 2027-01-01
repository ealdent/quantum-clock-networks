# Smooth first-jet directions on the embedding patch

Import `SliceJet` and open `ADM.Slice`. The theorem `Direction.compose f hn hb hm hc` proves that the full field-dependent hypersurface bracket defines a direction on the plot test domain.

`JetRegular f S Φ` asks for joint smoothness in the spatial label and first immersion jet for labels near each point in the finite set $S$ and jets in the frame domain. The result `Direction.of_jet` applies to $U(A)(x)=Φ(x,jA(x))$. Jointly smooth plots stay smooth under $U$. The derivative along a real plot $Y$ is
\[
 DΦ(x,jY_p(x))\,[0,j\dot Y_p(x)].
\]
The interchange of time and spatial differentiation uses `jet_deriv`. Equality of the spatial germs of the two velocities implies equality of their first jets. Agreement of the velocities at isolated points alone would be insufficient.

`Direction.deform_jet` allows the lapse and shift to depend smoothly on the local immersion jet. In `Direction.compose` the shift includes $q^{-1}(N\,dM-M\,dN)$, evaluated at the current embedding. The separately checked `shiftBracket_deriv` and `compose_deriv` expose the extra term
\[
 dY_p(x)\left[(D\,\mathrm{up})_{jY_p(x)}[j\dot Y_p(x)](N\,dM-M\,dN)\right].
\]
Here $\mathrm{up}$ is the frame's inverse spatial metric map. The four original smearings are fixed functions of the spatial label. This verifies regularity and the first-variation rule, without assuming a global flow or a quantum representation.

Both Lean modules passed serial `-j2 --trust=0 -DwarningAsError=true` checks. Printed axioms used only `propext`, `Classical.choice` and `Quot.sound`.
