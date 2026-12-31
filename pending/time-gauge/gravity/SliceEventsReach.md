# Nearby pairs of spacetime events on embedded torus lifts

The namespace is `ADM.Slice.LocalAction.Torus`. Import `SliceEventsReach` for all results.

For any smooth family of frames with deck-periodic admissibility patch and normals, let \(A\in EU(F,\delta)\) be a smooth equivariant lift whose jets lie in every frame's patch, with a strictly positive lower Lipschitz bound. For sites \(x,y\) distinct modulo \(2\pi\), `EU.reach` shows that every sufficiently nearby pair of first jets at these sites occurs on one such lift. Both event values and both full spatial derivatives vary independently. `EU.reach_near` permits the sites themselves to vary in a joint neighborhood as well. It needs only the open common patch and the periodicity hypothesis.

## Construction

Choose smooth periodic scalar masks equal to \((1,0)\) near \(x\) and \((0,1)\) near \(y\). At the first site add the first mask times
\[
     v+L(\sin(p-x)),
\]
with componentwise sine, and use the second mask with the analogous expression at \(y\). The increments are the requested jet minus the original jet at each site. Unit derivative of sine at zero and locally constant masks give the two jets exactly.

`small_periodic` controls both the perturbation and its first spatial derivative over the cover by joint smoothness and compactness of a fundamental box. `EU.perturb` uses the admissibility margin and bounds the derivative by half the original lower Lipschitz constant. This preserves the global embedding. No boundedness of \(A\) on the cover is needed.

## Horizontal event pairs

`EU.horizontal_radius` gives one positive radius for the time offsets \(r-t,s-t\) and the two tangent deviations from \(v\mapsto (0,v)\). `EU.horizontal_reach` gives the corresponding neighborhood statement. `EU.band_reach` instantiates it on the Einstein band for \(|t|<a\), including \(x=0\) and any fixed separated \(y\). The radius may depend on the spatial pair. These are local reachability results and require no operator-valued readings or assumptions on their commutators.
