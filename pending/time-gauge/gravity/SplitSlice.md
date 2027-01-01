# Clock slices of normalized joint states

Import `SplitSlice`. In `ADM.Split.Clock`, a joint vector has geometric components \(\chi_i\in H\) indexed by the clock basis \(i\in\kappa\). The [Hilbert sum representation](SplitSliceMap.lean) uses \(\chi\in\ell^2(\kappa,H)\), so \(\|\chi\|^2=\sum_i\|\chi_i\|^2\). The index type may be infinite. The components need neither orthogonality nor a common geometric direction.

The linear map \(T_\chi:H\to\ell^2(\kappa,\mathbb C)\) has coordinates

\[
 (T_\chi x)_i=\langle\chi_i,x\rangle.
\]

The conjugate-linear slot contains the state component. This gives coordinates in the conjugate clock space. The map `basisSlice` realizes the same coordinates in any target space with a specified Hilbert basis.

## Finite tests

For every finite family \(v_i\in H\) and every \(C\ge0\) bounding all the row sums \(\sum_j|\langle v_i,v_j\rangle|\), the [trace estimate](SplitSlice.lean) gives

\[
 \|T_\chi x\|\le\|\chi\|\,\|x\|,\qquad
 \sum_i\|T_\chi v_i\|^2\le C\|\chi\|^2.
\]

Thus `slice_slices` and `basisSlice_slices` establish [Slices](SplitSliceBase.lean) when \(\|\chi\|\le 1\). For a raw family, `slices_of_summable` takes both summability and the upper bound on the sum of squared component norms.

The [finite Gram bound](SplitSliceGram.lean) follows by expanding the squared norm of \(\sum_i a_i v_i\), using \(2|a_i||a_j|\le |a_i|^2+|a_j|^2\), and exploiting symmetry of the absolute Gram entries. Taking \(a_i=\langle v_i,x\rangle\) and applying Cauchy–Schwarz gives \(\sum_i|\langle x,v_i\rangle|^2\le C\|x\|^2\). Apply this inequality to each component \(x=\chi_k\) and sum over the clock basis. The bound requires no assumptions about a clock Hamiltonian, a constraint equation, or the dynamics of the joint state.
