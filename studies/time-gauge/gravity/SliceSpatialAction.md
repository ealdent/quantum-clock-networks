# Spatial translations before imposing neutrality

In `ADM.Slice.NeutralPoint`, `T d` acts on the full occupation space by
\[
 (T(d)v)_\mu=e^{-i d\cdot p(\mu)}v_\mu.
\]
`T_add`, `T_cancel`, `T_period` and `T_continuous` give a strongly continuous
unitary action of the spatial torus. `T_fixed_iff` identifies its entire fixed
space with `neutral`. For a nonzero momentum component, translating by
\(\pi/p_j\) reverses the corresponding coefficient. This proves the converse
without assuming eigenvectors span an unspecified physical representation.

`rotor_conjugate` pulls both coherent transforms through the same phase
rotation of the Gaussian integration variables. Applying `metric_turn` gives
`pointFull_covariant`, with the plus sign
\[
 T(d) A_t(x)=A_t(d+x)T(d).
\]
The raw local metric is self-adjoint. `pointFull_uniform` bounds each
component uniformly over all sites, all times, all Planck parameters and all
frames and widths at fixed chart window. The proof uses compactness of the
clipped data at one site, then exact translation covariance.

`wholePath` quantizes the same invariant bounded Hamiltonian symbol on the
whole tower. Uniqueness of the operator evolution gives `T_pathFull` and
`pathFull_restrict`. With \(J\) the isometric inclusion and the time argument
used both in the raw symbol and the evolution, `evolvedFull_compress` gives
\[
 J^*U_{\rm full}(t)^* A_t(x) U_{\rm full}(t) J
 = U_{\rm neutral}(t)^* (J^*A_t(x)J) U_{\rm neutral}(t).
\]
`evolvedFull_covariant` retains translation covariance at every time.
The proof works even when the raw observable takes a neutral vector out of
the neutral sector. It does not identify the compression of a product with
a product of compressions. The chosen extension to charged sectors uses the
same clipped dynamics. No claim of uniqueness among extensions or spacelike
commutation is needed.
