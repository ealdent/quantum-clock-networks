# A finite-window bound on encodings into neutral states

`ADM.Slice.Tidal.Fock.Thermal.capacity` applies to any finite orthonormal family of neutral radiative vectors. Summing their probabilities of energy at most \(A\) gives at most the number of neutral radiative occupations of energy at most \(A\). Indeed, every charged coefficient vanishes by `Escape.support`. Exchange the two finite sums, then use Bessel's inequality on each remaining output ket.

`Thermal.count` applies this to the images under a linear isometry \(J\) of all radiative input kets of energy at most \(B\). If each ket of energy \(E\) retains weight at least \(d\) below \(E+M\), monotonicity of the cutoff gives
\[
 d\,N_{\mathrm{rad}}(B)\ \le\ N_{\mathrm{neutral}}(B+M).
\]
There is no assumption that \(J\) preserves energies, maps kets to kets or is surjective. The proof allows arbitrary real \(B,M,d\). A strict obstruction requires a positive \(d\) and an independent counting estimate that violates this inequality at some \(B\).
