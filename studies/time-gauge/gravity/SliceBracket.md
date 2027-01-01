# Pointwise hypersurface deformations

Import `SliceBracket`. The theorem `ADM.Slice.deform_bracket` uses `SliceDeform`'s actual surfaces, first jets, affine lines and derivative. At the spatial point \(x\), it assumes smoothness of \(E,N,M,S,T\) and membership of \(jE(x)\) in the chosen open frame patch. Let \(B=dE\), \(n_E=n\circ jE\), and \(F_{N,S}(E)=N n_E+B S\). With the first field differentiated in the direction of the second, the result is
\[
 D F_{N,S}(E)[F_{M,T}(E)]-D F_{M,T}(E)[F_{N,S}(E)]
 = F_{\,dM(S)-dN(T),\,dT(S)-dS(T)+(N\,dM-M\,dN)^\sharp}(E).
\]
Here \(D F(E)[U]\) means the ordinary derivative at \(r=0\) of \(F(E+rU)(x)\). The raising map is evaluated on the original immersion jet. Reversing the order of the two derivatives reverses the whole bracket.

`Deformation.deform_line` verifies the existence and formula for each directional derivative. `Deformation.split_jet` uses symmetry of \(d^2E\) to split the jet of a deformation into normal and spatial transport, a tilt and a reparametrization. Applying `Frame.dn_tilt` and `Frame.dn_reparam` gives `Deformation.normal_variation`,
\[
 d n_{jE}[jF_{M,T}(E)]
 =M\, d n_{jE}[j n_E]+d n_E(T)+B(dM)^\sharp .
\]
The two contributions proportional to \(NM\) cancel in the bracket. The spatial normal derivatives cancel against the differentiated normal part of \(F\), and symmetry cancels the remaining Hessian terms. All event dependence of the frame is retained until these cancellations.

The result is local and geometric. It does not use a gravitational equation of motion, a representation on a space of quantum states, or a prescribed Lie algebra for their operators.
