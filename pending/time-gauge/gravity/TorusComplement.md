# Smooth uniqueness and stability of the complementary momentum

The Lean results in `ADM.Quantum.TorusAtlas.Complementary` identify an arbitrary smooth vacuum slice from its log scale, its flat transverse traceless (TT) coordinates, and a branch choice. The unknown part of the momentum needs no prescribed Fourier envelope, derivative bound or analytic extension. The measured coordinates must lie in the existing atlas domain. This is a result about the classical constraint surface near a flat expanding or contracting slice.

## What the data determine

Write \(r=d_1\), \(q=e^{2r}(\delta+h)\), \(P=\pi-c\,dV(q)\), with \(c\ne0\) and \(\Lambda=3c^2/16\). Here \(dV\) is the variational derivative of total volume, represented by \(v q^{-1}/2\). The gauge requires \(h\) to be symmetric, trace free and divergence free in the flat metric. `Slice` requires the five homogeneous shear components and every nonzero Fourier TT component of \(h\) and \(e^{2r}P\) to equal the measured position and momentum coordinates. The order of the two quadratures and the normalization of the polarizations are those of `TensorForm.Index` and `TorusAtlas.frame`.

* `recover` works with arbitrary smooth \(z\) and an actual `ADM.State R` satisfying `LatticeExact.Vacuum`. In the gauge, at fixed readings \(d\) inside the ball, the pointwise test
  \[
    \sup_{x,i,j}\left|\frac{2e^{-r}}{c}P^{ij}(x)\right|\leq \frac{1}{40000}
  \]
  implies \(z=u.z(d)\), \(w=u.W(d)\) and zero translation charge. The numerical threshold in `Small` is sufficient and conservative.
* `unique_iff` gives exactly one such smooth representative if and only if the three Fourier translation charges vanish. `actual_margin` proves every chart solution satisfies the stronger bound \(1/80000\).
* `recover_along` requires that test at **one** member of a connected family. Only joint continuity in parameter and space of \(P\), and continuity of \(r\), are needed for the propagation argument. The parameter can be an interval as a subtype. At every parameter the family must satisfy the vacuum equations, have the stated gauge and measurements, and remain in the coordinate ball. The selected set of parameters is closed by pointwise continuity. It is open by the stricter chart bound and compactness of the spatial period cell. This forbids switching branches along such a family. `projected_along` gives the corresponding result for the centered equations.
* `two_branches` in [TorusComplementBranches.lean](TorusComplementBranches.lean) proves the need for a choice. At \(r=0,\ q=\delta\) with zero TT data, \(P=b\delta\) gives energy density \(-3b(b+c)/2\) and zero spatial constraint. Both \(b=0\) and \(b=-c\) are exact vacuum solutions with identical readings. Their **unshifted** momenta are \(+c\delta/2\) and \(-c\delta/2\), respectively. The second fails the smallness test. This gives two examples and classifies the constant isotropic candidates only.

## Quantitative estimate

Let \(q_0=\delta+h\) be the metric before applying the scale factor, \(v_0=\sqrt{\det q_0}\), \(a=2e^{-r}/c\), and assume \(h\) is flat TT. The normalized scalar residual `LatticeChart.scalarEq` and centered vector residual `vectorEq` are
\[
 S(P)=q_0:P-a\left(v_0^{-1}\operatorname{kin}_{q_0}(P,P)-v_0 R(q_0)\right),
 \qquad V(P)=-\tfrac12\operatorname{center}\operatorname{flux}(q_0,P).
\]
Here \(\operatorname{kin}_{q}(P,P)=P:(qPq)-(q:P)^2/2\). Write \(\delta S=S(P)-S(P')\), \(\delta V=V(P)-V(P')\), and \(A=P-P'\). Assume \(A\) is symmetric and orthogonal to all smooth flat TT tensors. Let
\[
 B(P)=v_0^{-1}\left(2q_0Pq_0-(q_0:P)q_0\right),\qquad
 Z=h-a B((P+P')/2).
\]
If the absolute values of all entries of \(h\) and \(Z\) are bounded by \(n\ge0\) with \(297n\le1\), `stability` proves
\[
 (1-297n)^2\|A\|_2^2
 \ \le\ \|\delta S\|_2^2+4\|\nabla\Delta^{-1}\delta V\|_2^2.
\]
All norms use the normalized torus average and Euclidean entry sums. The zero mode is removed before inverting \(\Delta=\sum_i\partial_i^2\). Both sides are defined in smooth fields. The right hand side is the scalar \(L^2\) norm squared plus four times the squared homogeneous \(H^{-1}\) norm of the centered vector. `smooth_unique` follows for \(297n<1\) and equal residuals. The estimate covers nonzero residuals as well. `chart_estimate` takes \(P'=u.P(d)\) and proves the bound with \(1-297n=103/400\) and the actual residual of \(P\). Only the normalized momentum entries, the existing metric bound and the inverse volume bound are used.

## Matching the spacetime slicing variables

In the notation of §11 of the slicing argument, \(H=-c/4\), \(\alpha=e^r\), \(p=P/(H\alpha)\). Thus \(aP=-p/2\), so the branch test is \(\sup_{x,i,j}|p^{ij}(x)|\le1/20000\). Direct substitution gives \(\Psi_1=-2S/(H\alpha v_0)\). For symmetric \(P\), expanding the two divergence terms of `flux` gives
\[
  V_j=H\alpha\,\operatorname{center}
  \left[\partial_i((q_0)_{jk}p^{ik})-\tfrac12 p^{ik}\partial_j(q_0)_{ik}\right].
\]
This explains why the measured vector norm in the Lean estimate has the same derivative order as the \(|D|^{-1}\) form of \(\Psi_2\). These changes of notation are a direct comparison on paper. The formal theorems use `scalarEq` and `vectorEq` throughout.

## Derivation

1. `lap_poisson` constructs a smooth scalar Poisson inverse from the library's real Fourier synthesis. Lower each nonconstant TT coefficient by \(-1/|k|^2\), apply this to each matrix unit times the scalar, then sum the corresponding entries and divide by two. At every nonzero frequency the TT projection has trace two. This proves the scalar inversion identity by the Fourier detector, with the mean removed.
2. `flat_surjective` gives \(A_{ij}=f\delta_{ij}+\partial_i X_j+\partial_j X_i\) and \(\bar X=0\). For \(T=\operatorname{tr} A,\ V=\operatorname{div} A\), set \(r_0=\Delta^{-1}\operatorname{div} V\), \(g=(3r_0-T+\bar T)/4\), \(f=(T-2g)/3\), \(X_j=\Delta^{-1}(V_j-\partial_j(f+g))\). Then \(\operatorname{div} X=g\), and the constructed tensor has the same trace and divergence as \(A\). Their difference is both TT and orthogonal to all TT tests, hence zero.
3. `constraint_pair` is the exact midpoint polarization, including the integrated vector equation,
   \[
     \langle A,f(q_0-aB((P+P')/2))+\mathcal L_X q_0\rangle
     = \langle f,\delta S\rangle-2\langle X,\delta V\rangle.
   \]
   The trace and Lie terms use the same \(f,X\) from the flat decomposition. The curvature cancels because the metric is fixed. The mean of \(X\) vanishes, so the centered equation suffices.
4. `dual_bound` applies `TorusLapse.lower` to bound the left side below by \((1-297n)\|A\|_2^2\). `weak_poisson` integrates the right hand side by parts and `residual_bound` completes squares. The flat estimate \(\|f\|_2^2+\|\nabla X\|_2^2\le\|A\|_2^2\) closes the bound.

## Scope and replay

Import `TorusComplement` for the chart and connected results, or `TorusComplementBranches` for those and the explicit counterexample. The scratch check uses `lean --trust=0 -DwarningAsError=true -j2` one module at a time with the existing torus dependencies. The modules in dependency order after the `TorusComplement` prefix are `Laplace`, `Kernel`, `Poisson`, `Split`, `Decomposition`, `Polar`, `Stability`, `Caps`, `Chart`, `Connected`, `Curve`, `Slice`, `TorusComplement` with no suffix and `Branches`.

This replaces a spectral cost assumption on the **unknown complementary momentum** in comparing smooth solutions with the chart. It does not show that evolved TT readings satisfy a preassigned analytic envelope, construct a spacetime evolution, choose a marking or time orientation, classify all large solutions, or imply a quantum representation. For slices arising in a separate construction, the gauge, measured coordinates, branch at one time and domain of comparison still have to be supplied.
