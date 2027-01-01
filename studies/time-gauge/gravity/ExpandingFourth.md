# Fourth-order correction on the Einstein–scalar wave domain

All results are in `ADM.Quantum.Response.Fourth`. The underlying space consists of smooth positive metrics and real scalars on the three-torus, with the existing contact-subtracted polynomial wave operators. Write \(I\) for the normalized coordinate integral, \(v=\sqrt{\det q}\), \(\sigma=\sqrt v\), \(\nu=1/\sigma\), \(V=I[v]\), and \(R_N=I[Nv\mathcal R]\). Here \(\mathcal R\) denotes scalar curvature and \(R=R_1\). The multiplication operator \(M\) acts by the **integrated** label. The symmetric kinetic pairing \(\Gamma_N\) uses a prescribed proper lapse \(N\), whereas a prescribed half-density \(r\) gives proper lapse \(r\nu\).

## Local expression and integrated trace

`ExpandingFourth.lean` imports the tensor calculation and the cancellation. In `curvature_momentum` the actual momentum of \(R\) is the density
\[
  P^{ij}=v(\mathcal R q^{ij}/2-\operatorname{Ric}^{ij}),\qquad P_\phi=0 .
\]
The proof uses the smeared potential variation at zero scalar, symmetry of the Levi-Civita Ricci tensor and independence of the scalar. `einstein_contraction` contracts \(P\) with the Lorentzian kinetic map. Arbitrary external smearings separate smooth fields. Thus `density_eq` is an equality of local fields, before integration,
\[
  D_4=\gamma_1(v\mathcal R,v\mathcal R)
     =v(\operatorname{Ric}_{ij}\operatorname{Ric}^{ij}-3\mathcal R^2/8).
\]
Write \(F=I[D_4]=\Gamma_1(R,R)\). `conformal_variation` concerns the **integrated** Euler variation under \(Z_f q=2f q,\ Z_f\phi=0\),
\[
       Z_f F=-I[fD_4].
\]
It holds for every local field \(f\), without asserting that the corresponding density identity holds before integration.

`pure_cross` restricts the coupled Hamilton–Jacobi cross identity to scalar zero along metric tangents, then transports the metric result to every scalar background. This gives \(\Gamma_N(B,R_M)=\Gamma_M(B,R_N)\) for a metric functional \(B\) annihilated by every spatial shift. `principal_pair` gives \(\Gamma_N(V,R)=-R_N/8\) by the torus divergence identity. Applied to \(V,R,R\), the previously verified cyclic symbol identity `HJ.sym3` therefore leaves
\[
  \Gamma_N(V,\Gamma_M(R,R))=\Gamma_M(V,\Gamma_N(R,R)).
\]
At \(M=1\), global metric homogeneity of \(\Gamma_N(R,R)\) of degree \(-1/2\) yields `trace_identity`, namely \(\Gamma_N(V,F)=\Gamma_N(R,R)/8\). As \(\Gamma_N(V,F)=-Z_NF/8\), this proves the local trace equation after integration. This argument uses the integration by parts in the ADM symbol identities. It does not assume an independent curvature-square variation or a contracted Bianchi formula. Both proper lapse profiles stay fixed during this calculation. `variation` and `trace_half` subsequently evaluate the result at the required profile for each configuration.

## Signs and exact wave equation

The commutator is \([A,B]=AB-BA\). `ricciPair_exact`, `trace_density` and `feedback_exact` give
\[
  \mathrm{ricciPair}_r=-2M_{I[r\nu D_4]},\qquad
  [\mathrm{traceDrift}_r,M_F]=\tfrac18\mathrm{ricciPair}_r,\qquad
  \mathrm{feedback}_{a,r}=a^2 M_{I[r\nu D_4]}.
\]
The carrier \(B_r=\mathrm{core}_{\kappa,r}+ic\,\mathrm{traceDrift}_r\) therefore satisfies
\[
  i a^3[B_r,M_F]=-\mathrm{feedback}_{a,r}
       \quad\text{if}\quad ac=-4 .
\]
For \(\varepsilon=e^{-t}\) the added tilt is **\(+i a^3\varepsilon^{2/3}F\)**, with \(a^3=-64/c^3\). `phase` uses the exact second-order commutator polynomial for this tilt. No exponential of an unbounded operator is needed.

`corrected_eq` assumes \(3c^2/8=2\Lambda,\ ac=-4\) and the interaction \(\kappa\phi^2/2+b\phi^3/6+d\phi^4/24\). For every \(t,r\) the corrected normal is exactly
\[
 B_r+\varepsilon\,\mathrm{cubic}_{b,r}
 +\varepsilon^{4/3}\mathrm{spatialChange}_{a,r}
 +\varepsilon^2(\mathrm{remnant}_{d,r}+\mathrm{sixth}_{a,r})
 +\varepsilon^{8/3}\mathrm{nextDrift}_{a,d,r}
 +\varepsilon^{10/3}\mathrm{nextPair}_{a,d,r}.
\]
`sixth_eq` and `nextPair_eq` identify their multiplier coefficients as \(2a^4\Gamma^h_r(R,F)\) and \(a^6\Gamma^h_r(F,F)\). The next drift is \(ia^3[\mathrm{remnant}_{d,r},M_F]\). `damped_tracks` and `even_damped_tracks` also apply the fixed scalar quadratic tilt when \(\kappa=m^2+(-3c/8)^2\).

## Consequences and limits

* `ExpandingFourthSharp.lean` proves that the original \(2/3\) rate has a nonzero fixed witness. `polarized_density` gives the two tensor polarizations of the Hessian of \(F\) at the flat configuration eigenvalue \(k^4/2\). This is a witness inside the unrestricted theory.
* `solves_iff` says every metric-only correction solving this order differs from \(a^3 F\) by a functional annihilated by every local conformal variation. `unique` proves uniqueness as an integrated label at degree \(-1/2\). Without that degree, `ExpandingFourthChern.lean` exhibits the distinct infinitesimally spatially invariant solutions \(a^3 F+\beta\,\mathrm{CS}\). `quadratic_detectable` distinguishes the quadratic effect of those choices on the proper-lapse contraction.
* `ExpandingFourthFrame.lean` proves that all four tilts are obtained from one scale-independent frame, conjugated by the original scaling. `damped4_HH` and `damped4_DH` retain the exact scaled shift and half-density transport at every finite scale. `damped4_separates` retains full metric separation by normalized scalar commutator readings. These identities do not use the model or branch equations.
* `ExpandingFourthOptimal.lean` proves a sharp rate in the precise `Tracks` sense. The remainder is a finite sum of fixed operators times \(e^{-d t}\) for \(d\ge\delta\). For any interaction and cosmological constant, every finite sequence of common local tilts has \(\delta\le4/3\) if it admits such a description about any limiting operators. Even the list length, coefficients and labels may vary with \(t\). `four_profiles` needs only the four fixed lapse profiles \(1,s,f,sf\) because they preserve a nonzero calibrated matter reading at exactly the exponent \(4/3\). `even_optimal` attains that bound when \(b=0\) under the branch equations. `even_words` propagates the rate to each fixed noncommutative polynomial in the damped normals.

These are algebraic identities, finite-power remainders and pointwise limits on the polynomial domain. Neither a physical inner product nor convergence in Hilbert operator norm nor an all-orders summation is assumed or obtained.

## Sharp cubic obstruction from the unit coordinate lapse

`ExpandingFourthCubic.lean` completes the rate statement for every interaction in `Model`. Its theorem `optimal` proves
\[
 \max\mathrm{attainable}(u,\Lambda)=
 \begin{cases}
   4/3 & b=0,\\
   1 & b\ne0
 \end{cases}
\]
under the branch equations. The lower bounds use the same three metric corrections in both cases. For \(b\ne0\), `one_profile` needs only \(r=1\) for the upper bound, with no branch hypothesis.

The key is that a scalar-dependent tilt can change the apparent scalar force and the scalar drift simultaneously. Put \(X=iD_{\mathrm{slide}\,1}\), the constant translation derivative in the scalar. At \(z\) use the ordinary linear scalar probe \(\Phi_z=I[\sigma(z)^3\phi]\), with its smearing **frozen** while computing the commutator. The factor cancels the inverse scalar kinetic coefficient at \(z\). For an operator \(A\) consider the linear prescription
\[
 (T(A)p)(z)=-([A,M_{\Phi_z}]\,1)(z)\,p(z).
\]
`lift_extraction` chooses a linear extension to all operators, requiring this equality whenever the right side defines an endomorphism of the polynomial domain. For the initial unit-lapse normal \(A\), `projected_scaled` and `projected_scaled_br` give \(T(A)=0\) and \(T([A,M_a])=[X,M_a]\). Higher brackets contribute zero to \(T\). For a tilt of coefficient \(k\), `ForceLaw.project` therefore changes \(T\) by \(k[X,M_a]\), and `ForceLaw.transport` transports \(X+T(A)\) by that same tilt.

It follows that \([X+T(A),A]\) equals the original force after every finite list of common tilts (`force_stack`). Its coefficient at \(\varepsilon\), applied to \(1\) and evaluated at the flat metric with \(\phi=1\), is exactly \(b/2\) (`cubic_force`). A finite-power remainder of order \(\delta>1\) would pass through this fixed quadratic expression, contradicting that coefficient. The linear extension uses only vector-space splitting. No boundedness or continuity of that extension, and hence no obstruction for arbitrary operator topologies, follows from this proof.
