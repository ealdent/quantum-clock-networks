# Finite history samples and geometric constraint closure

The modules use `ADM.Slice.Sample`. Fix a `Direct.Bundle`, a finite set of spatial tests, regular lapse and shift pairs \(A=(N,B)\), \(D=(M,C)\), and real history representatives \(r_i\). All sampled charts use the same patch. Write \(G_i(A)\) for the actual geometric generator at \(r_i\), and \(P_i\) for a bounded linear operator on the coefficient space. The generators act on the common algebraic domain of surface tests.

`SliceSampleGenBase` defines `gen` by \(\sum_i P_i G_i(A)\), with each \(P_i\) acting by postcomposition. `raised` independently samples \(i\hbar\) times the generator of the geometric composition using each chart's own induced inverse metric. By commutation of postcomposition with differentiation, `gen_mul_apply` gives

\[
 G(A)G(D)\Psi=\sum_{i,j} P_i P_j\, G_i(A)G_j(D)\Psi .
\]

This retains the operator order even for compressed effects. No idempotence, commutation or normalization of the coefficients enters this formula.

The theorem `hypersurface` in `SliceSampleGen.lean` assumes \(P_iP_j=\delta_{ij}P_i\). The double sum collapses and the pointwise geometric bracket gives \([G(A),G(D)]=\mathrm{raised}(A,D)\) on the entire test domain. The proof works for every real \(\hbar\), including zero. `proj_hypersurface` applies this to the projections of any measurable finite partition of the history line. The cell representatives can be arbitrary real numbers.

On the associated sampled tensors `gen_atom` differentiates the symbolic factor and multiplies it by \(-i\hbar\), leaving the packet and partition unchanged. `raised_atom` expresses the raised action as the difference of the two ordered symbolic derivatives. This avoids adding smoothness assumptions in the history parameter on the inverse induced metric. Neither exact closure after a general compression nor convergence as the partition is refined is asserted here.
