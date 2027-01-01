# Which density weights permit a nonzero covariant transition kernel?

Work on the real algebra \(R=C^\infty(\mathbb T^3,\mathbb R)\) with normalized coordinate average \(I\). Each axial shift acts on the real smearing functions by
\[
  \rho^w_{i,h}f=h\,\partial_i f + w(\partial_i h) f.
\]
The weight here refers to this action on smearings. If an application assigns a weight to the integrated density, its relation to \(w\) must be derived separately.

## Classification

For a real bilinear form \(B\) on \(R\), require
\[
 B(\rho^w_{i,h} f,g)+B(f,\rho^w_{i,h} g)=0
\]
for every coordinate and all smooth real \(h,f,g\). The result is an equivalence. The zero form works for all weights. Every other solution has exactly one of the following forms, with \(c=B(1,1)\).

| Weight | Covariant form |
| --- | --- |
| \(1/2\) | \(B(f,g)=c I[fg]\) |
| \(1\) | \(B(f,g)=c I[f]I[g]\) |

The proof assumes neither symmetry nor positivity, and no continuity of \(B\). For a positive transition kernel \(B(f,g)=\langle jf,jg\rangle\) with \(j\) real linear, \(c=\|j1\|^2\). At weight one the map satisfies \(jf=I[f]j1\), so all zero-mean directions vanish. At weight one half a nonzero map is injective. Normalizing by \(\|j1\|\) determines a unique linear isometry from the mean-square completion into any complete target. Dense image makes it an isometric equivalence. These statements include genuine nonzero Hilbert-space realizations of both exceptional actions.

For a complex target one can impose the equation on the real inner product alone. The stronger equation for the full complex inner product additionally forces the imaginary part to vanish on every pair of real tests. This distinction matters if only the real equation has been established for a physical construction.

## Why the two exceptional weights occur

Taking the constant shift and the unit test gives \(B(1,\partial_i f)=0\). Using the Leibniz rule inside the constraint gives
\[
 w B(\partial_i h,f)=(1-w)B(1,(\partial_i h)f).
\]
With \(s=\sin x^i\), \(c_i=\cos x^i\) and suppressing the axis and weight on \(\rho\), one has the finite identities
\[
 \rho_{f c_i}s-\rho_{f s}c_i=(1-w)f,\qquad
 s\rho_{f c_i}g-c_i\rho_{f s}g=-wfg.
\]
Both sine and cosine are derivatives. Applying the bilinear equation twice and the preceding derivative identity yields
\[
 w(1-w)\big(B(f,g)-B(1,fg)\big)=0.
\]
Away from weights zero and one, the resulting product formula in the derivative identity makes \((2w-1)B(1,(\partial_i h)f)=0\). Products of derivatives with arbitrary tests span the whole algebra because \(s^2+c_i^2=1\). At weight zero, any test constant along one axis instead pairs to zero with every other test. Applying this on a second axis removes both trigonometric probes, forcing the full form to vanish.

To identify the surviving linear functional, a periodic first moment gives a primitive modulo the mean along each circle. Removing these three total derivatives leaves the constant \(I[f]\). Thus any real linear map that kills all coordinate derivatives factors through the mean, even with an arbitrary real vector space as target. The reverse implications follow from Stokes applied to \(hfg\) and \(hf\).

## Lean entry points

All new declarations lie in `ADM.Quantum.DensityCov`.

* `DensityCovBase` defines `ρ`, `Ward`, `Invariant`, and `kernel`.
* `DensityCovWard` derives the purely algebraic obstruction `Ward.zero`.
* `DensityCovMean` proves `average_unique`, using the shared `TorusExact` first-moment identities.
* `DensityCovForms` proves `ward_iff` on arbitrary bilinear forms.
* `DensityCov` proves `invariant_iff`, `Invariant.zero`, `Invariant.one`, `Invariant.half`, and `Invariant.half_injective`.
* `DensityCovModels` constructs the real mean-square Hilbert completion and proves `nonzero_iff`.
* `DensityCovUnique` proves `Invariant.half_factor` and `Invariant.half_equiv`.
* `DensityCovComplex` proves `complex_iff` and the full complex classification for real test functions.

The theorem classifies the infinitesimal covariance equation itself. Deriving it from specified ADM constraints and choosing a physical inner product remain separate steps.
