# Tensor channels in an open cone

The namespace is `ADM.Quantum.HJ.TensorCubic.Shell`. The statements refer to the cubic Einstein vertex on the flat torus, the real transverse and traceless (TT) basis in `LatticeTTBasis`, and physical momentum-conserving triads. Write \((x,y,z)\) for the three site frequencies and \(S=x+y+z\).

## Six independent coordinates

In `EinsteinCone`, `rich` gives a fixed \(0<C\le1\). At **every** positive integer scale \(n\), there is a family of at least \(Cn^6\) triads satisfying

\[
 \tfrac52 n<x<\tfrac72 n<y<\tfrac92 n<z<\tfrac{11}2 n,
 \qquad |V|\ge n^2 .
\]

Their supports are distinct as unordered sets of sites. Different supports may share sites. Distinct supports suffice for the orthonormality theorem in `DeSitterTriadBase`. The weaker bounds in `lower` use a single constant and an eventual filter.

Start from \(u=(3,0,0),v=(0,4,0),w=-(u+v)\), whose normalized TT tensors have angular coefficient \(-697/25\). Project these fixed tensors onto the TT planes of \(p,q,-p-q\). The rescaled directions determine the limits of these projections and the kernel with its two spatial derivatives. Pulling these limits back along the scaled lattice coordinates gives a radius \(\varepsilon>0\) throughout which the rescaled projected angular coefficient is below \(-16\).

Orthogonal projection decreases squared tensor norm. Cauchy–Schwarz in the two-dimensional polarization spaces gives one of eight canonical channels with at least one eighth of the projected squared vertex. The all-cosine phase contributes a factor \(-1/4\). Reflecting the third momentum gives the catalog convention \(p+q=d\). This argument permits discontinuous basis choices.

Independently perturb all six integer coordinates of \(nu,nv\) by offsets from zero to \(\lfloor\varepsilon n/2\rfloor\). All three rays are forward. The disjoint radial bands recover the first and second sites from each support. The grid thus supplies exactly \((1+\lfloor\varepsilon n/2\rfloor)^6\) distinct supports. The proof gives existence of a uniform radius without a numerical estimate of its size.

## Exact threshold for a positive weight

For any catalog, `threshold` in `EinsteinConeThreshold` proves

\[
 \sum_{g\in\mathrm{Ordered}}\frac1{S_g^r x_g y_g z_g}<\infty
 \quad\Longleftrightarrow\quad r>3.
\]

For the upper bound, suppose \(z\) is largest and put \(b=(r+3)/2>3\). Then \(x^b y^b\le xy z^{r+1}\le xyzS^r\). The other two momenta fix the omitted momentum up to a finite polarization choice. Each site sum of \(k^{-b}\) converges by comparison with three one-dimensional series of exponent \(b/3>1\), including the coordinate planes. Adding the three bounds covers all choices of the largest frequency, including very unequal triangles. Theorems `upper_rpow` and `upper` in `EinsteinConeUpper` give the general upper bound and the specialization to \(r=4\).

At \(r\le3\), the weight is at least \(S^{-6}\) for \(S\ge1\). Every large shell therefore contributes a fixed positive mass. The proof uses the Cauchy criterion outside an arbitrary finite set, so it requires no assumption that consecutive shells are disjoint.

## Norm divergence in the physical space

On all sufficiently high triads with \(x,y,z\ge S/10\) and \(|V|\ge S^2/200\), suppose the magnitude of the catalog-oriented coefficient is at least \(A/S^3\) for some \(A>0\). Then the coefficients fail square summability by `critical`. The theorem `nonsummable` covers the stronger floor \(A/(S^2\sqrt S)\). The shell bounds imply both angular tests because \(n\le S\le14n\). Catalog orientation preserves the support and the frequency sum.

In `EinsteinConeDivergence`, `escape` shows that any net of physical vectors whose tested component magnitudes converge to a nonsquare-summable family must diverge in norm. Finite Bessel inequalities suffice, even with arbitrary phases and orthogonal additions. Theorems `ordered_diverges` and `diverges` apply this to exhaustive cutoffs by ordered channels and by sites, respectively.

A specific time-dependent response still needs its own coefficient estimates, including any cancellations from phases or switching. These results concern the tested cubic sector and establish no convergence claim for higher orders.
