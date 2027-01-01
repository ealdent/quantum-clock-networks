# Global matrix for the torus shear and wave chart

Import `TorusQuantum`. The namespace `ADM.Quantum.TorusQuantum` uses a
finite wave-site cutoff \(S\), a nonzero branch \(c\), a `ScaleTT.Frame`
\(b\) and a freely chosen positive `Width` \(\rho\). Every complex phase
coordinate indexed by `Fin 5 ⊕ ScaleTT.Mode S` is retained. The left five
are the homogeneous shear components in the orthonormal basis from
`TorusModuliBasis`. Each has
\[
 q_i=\sqrt2\,d\,\mathrm{Re}\,z_i/\rho,\qquad
 p_i=\sqrt2\,d\,\rho\,\mathrm{Im}\,z_i,\qquad d=b.\mathrm{unit}.
\]
The two conversion factors multiply to \(2d^2=2\hbar\), independently
of \(\rho\) (`shear_scale`). The right coordinates use the existing
circular decoder unchanged.

## Kernel and symmetry

`TorusQuantumBase` defines the real-linear `decode` and the full local
kernel
\[
 K_u(r,z)=\exp\!\left(\sum_i|z_i|^2\right) H_u(\mathrm{decode}(r,z)).
\]
Here \(H_u\) is the nonlinear function of the extended chart. Matrix
elements are `Bargmann.entry` derivatives at \((r,0)\) with both
occupation-factorial normalizations. `matrix_hermitian` and `matrix_smooth`
hold wherever the origin at \(r\) belongs to the chart.

`TorusQuantumOrbit` derives exact translation invariance from equivariance
of the chart's correction and invariance of the mean trace and pairing.
Translations fix both shear vectors and rotate the wave quadratures.
`TorusQuantumSelection` shows the corresponding diagonal phases leave the
kernel germ unchanged. A nonzero entry therefore preserves all three
components of momentum (`matrix_sector`). Each homogeneous quantum
contributes zero momentum.

## Restriction and comparison

* `TorusQuantumWave` uses `TorusModuli.Chart.H_germ_at` and
  `Bargmann.entry_raise_germ`. The zero extension along `Sum.inr`
  preserves the exponential factor, the normalization and both
  occupations. `matrix_wave` identifies every wave-only matrix entry
  on any overlap with the previous chart, including different centers.
* `TorusQuantumCompare` uses `Window.compare` to identify the correction
  and Hamiltonian whenever the scale and the two input fields agree.
  `TorusQuantumGrow` proves that `modeIn k` for \(k:S\subseteq T\)
  preserves the shear coordinates, extends waves by zero and preserves
  occupation momentum. `TorusQuantumCutoff` proves `matrix_cutoff` on
  the entire overlap. `matrix_independent` allows unrelated witnesses
  and centers at a fixed cutoff.
* `globalMatrix b ρ hc S` chooses a chart centered at each real \(r\).
  `global_germ` identifies the entire matrix near \(r\) with that of
  any valid fixed chart there, eliminating dependence on the choice.
  `global_smooth`, `global_hermitian`, `global_sector` and `global_zero`
  hold at all scales. `global_cutoff` gives exact equality on the old
  occupations at every scale. `global_wave` uses any original wave
  chart centered at \(r\). `global_wave_at` and `global_wave_germ` use
  any original chart on an overlap.

These are matrix compressions. A wave-only initial state may still
couple to states with nonzero shear occupation. Agreement of entries
does not imply that wave-only states are preserved by evolution or
that evolutions at different cutoffs agree. There is no assertion of
a self-adjoint operator with all particles and all wave numbers here.
