# Finite input states for the travelling-pair clock

Import `TorusGravitonInputFinite` and open `ADM.Quantum.Osgood.Pair`.
The proof uses `TorusGravitonVacuum`, `TorusOccupationBounds` and
`TorusBoundaryFinite`. The physical state \(x\) lies in the neutral Fock space.
`TorusAtlas.Clip.Boundary.particles` is the dense submodule of vectors with
finite support in the occupation basis. Coefficients may be arbitrary
complex amplitudes, including coherent superpositions.

## Empty high-frequency pairs

`finite_unused hx` gives \(R\ge0\) such that \(E^i_{00}x=x\) whenever
\(\mathrm{siteFreq}(i)>R\). Take a finite set of occupations supporting
\(x\), collect their mode labels and bound the frequencies of all labels
in that union. The action on each supporting basis vector then gives the
identity. The pair matrix-unit relations imply `finite_table hx`,
\[
 \langle x,E^i_{nm}x\rangle
    = \mathbf 1_{\{n=m=0\}}\,\|x\|^2
       \quad\text{for every } n,m \text{ and every such } i .
\]
`finite_empty hx` is the \(00\) entry. No normalisation is needed.
A finite expected particle number alone would not imply this exact
high-frequency identity, since occupied sites can be unbounded.

## Initial energy and time propagation

For any atlas window `w : Window u a` and fixed shear width `ρ`,
`finite_initial w ρ hx` gives \(D\ge0\), independent of the matched frame
\(\beta\), such that
\[
 \mathrm{loadEnergy}(\beta,\rho,w,x,0)\le D\,\hbar_\beta^{9/10},
 \qquad
 \beta.\mathrm{unit}\,\mathrm{allowance}(s)\le1 .
\]
`finite_growth w ρ hx hu` uses `Pair.energy_growth` to extend this to
all \(|t|\le a\), with an enlarged constant and `hu : ‖x‖ ≤ 1`.

The energy bound itself applies more broadly. Suppose the expected
occupation of *each* mode is at most the common finite number \(C\ge0\),
in the sense of `Occupation.ModeBound`. This can hold even when the
expected total number is infinite. With \(\|x\|\le M\), `initial_under_cap`
works uniformly for those states. `initial_of_modes` gives the explicit
choice
\[
 D=\mathrm{vacuumConstant}(s,a,\rho)
   \,\mathrm{allowance}(s)^{9/5}\bigl(1+\|x\|^2+C\bigr).
\]
For finite inputs, `finite_totalBound` supplies such a \(C\).

The proof integrates against the Husimi density
\(p_x(z)=|\mathrm{analyze}(x)(z)|^2\). The resolution identity gives total
mass \(\|x\|^2\), and `Occupation.ModeBound.moment` bounds every second
moment by \(\|x\|^2+C\). Divide by \(B=1+\|x\|^2+C\) to apply the existing
interpolation between the raw second moment and the deterministic
clipping cap. `InputMoments.weighted` justifies summation and integration
by the summable bound \(\mathrm{waveWeight}(i)a^2p_x(z)\), including
the two derivatives in the stiffness. `initial_meter` identifies this
integral with the actual measurement operator at time zero. The result
needs neither independence of the input modes nor a Gaussian input.
Density alone does not give a uniform energy rate for every neutral
vector. Any passage to general states must use the continuity or
contractivity of the specific observable being transferred.
