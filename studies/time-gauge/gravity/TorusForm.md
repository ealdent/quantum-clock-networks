# Energy weights and the neutral vacuum column

Import `TorusForm`. In `ADM.Quantum.TorusForm`, `Block S L` is definitionally
the occupation basis of `(TorusQuantum.model b ρ hc S).Basis L`, and
`H b ρ hc r S L` is its matrix `block L r`. The wave-site cutoff is \(S\)
and the occupation ceiling is \(L\). The vacuum is `vac S L`. All tested
states have zero total translation momentum.

For an occupation \(\mu\), write \(E_\mu=1+\sum_{j\in\mu}|k_j|\).
The five homogeneous modes contribute zero wave number. All witnesses
use the vacuum and waves only, so an additional positive cost assigned to
shear excitations would leave their norms unchanged. The notation
\(p\) below is the power in the **squared** norm
\[
 \|x\|_p^2=\sum_\mu E_\mu^p |x_\mu|^2.
\]
In particular \(p=1\) is the free energy form norm squared, and \(p=2\)
is the squared norm of applying \(E\).

## Results

Fix any finite logarithmic scale \(r\) and a common positive normalization
\(d=b.\mathrm{unit}\). For each target \(B\), there is a finite wave
cutoff such that all larger cutoffs and all \(L\ge3\) admit a unit vector in the weighted norm
with vacuum response greater than \(B\). This holds for every real
\(p\le2\), every diagonal width choice, every positive shear width and
each nonzero branch (`power_unbounded`). The widths may change with
the cutoff. At matched widths the witness can use three-particle states
alone (`matched_unbounded`). Thus even this restricted vacuum functional
cannot be continuous in the indicated norm with a cutoff-independent bound.

The diagonal conclusion `no_relative_form_bound` rules out a single \(K\)
with \(|\langle y,H y\rangle|\le K\|y\|_p^2\) across cutoffs, already
at the fixed occupation ceiling three. `form_unbounded` allows any
subtraction depending only on the occupation intensities, including a
different real diagonal counterterm in each block. `log_form_unbounded`
extends the failure to the weight \(E^2(1+\log E)\).

## Proof

* `TorusFormShell` and `TorusFormCost` select a pair or a triple on each
  of the \(N\) disjoint \(3n,4n,5n\) bands for \(1\le n\le N\).
  The earlier `ScaleTT.width_obstruction` gives an actual squared matrix
  entry at least \(Cn\), with \(C=\mathrm{widthConstant}(r,d)>0\).
  Wave restriction preserves it. Momentum selection puts it in the
  physical block. The selected occupations have energy at most \(16n\).
* `TorusFormFinite` aligns the test components with the selected entries
  \(V_i=H_{i0}\) and divides by their positive weights \(W_i\).
  Normalizing gives a response with square \(\sum_i |V_i|^2/W_i\).
  Hence if \(W_i\le D(n-1)\) on each band, the squared dual norm is at
  least \(C\sum_{n=1}^N n/D(n-1)\). A uniform bound therefore requires
  convergence of that series (`necessary_summability`).
* `TorusFormPower` gives \(CN/16\) at \(p=1\), and
  \((C/256)\sum_{n=1}^N 1/n\) at \(p=2\). `TorusFormLogWeight` bounds
  the logarithmically weighted sum below by
  \((C/256)[\log(1+\log(16(N+1)))-\log(1+\log16)]\).
* `TorusFormPolar` uses \((x\pm \mathrm{vac})/\sqrt2\) with \(x\) the
  weighted unit test above. These two vectors of unit weighted norm have
  identical occupation intensities. Their diagonal expectation difference
  is exactly twice the vacuum response, regardless of all
  excited-to-excited entries.

Every cutoff here is finite. The result concerns the given instantaneous
matrix in the specified occupation basis and weighted norms. It leaves
open convergence for stronger weights, different domains or representations,
changes to off-diagonal couplings, and time-averaged observables. An
unbounded form alone does not exclude self-adjoint realizations.
