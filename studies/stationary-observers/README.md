# What can a stationary observer change?

Private research draft, 18 December 2026. Prepared with substantial AI assistance. There is no claim of peer review, priority or experimental validation.

Start with Stationary_Observers.pdf. Pages 4–10 develop a test for finding local memories, choices and order in an unmarked finite table. Pages 22–28 give the physical support criterion, the sharp cost in a class of forests, an internal control model and the obstruction for independent feedback. Section 21 lists related work and verification boundaries. The appendices are additional results with their own assumptions.

The distinction that matters is between changing a term of a stationary constraint, conditioning on a register and applying an operation to an existing state. A strictly local deterministic operation on an existing state leaves disjoint marginals alone. The paper does not provide a derivation of observer agency or the thermodynamic arrow from stationarity alone.

## Reproduce the checks

Extract into a clean directory. Before rebuilding anything, verify the manifest from that directory.

```bash
sha256sum -c SHA256SUMS
bash verify.sh
```

On macOS use `shasum -a 256 -c SHA256SUMS`. Use the Lean 4.24.0 release pinned in lean-toolchain. Each Lean file is standalone and only imports the standard distribution. Set the LEAN environment variable to the path of the executable if necessary. The Python scripts were tested with Python 3.12.16 and NumPy 2.3.5. They require no network access, private inputs or external datasets. Keep Python assertions enabled. The stored run is verification.txt. Floating point outputs can vary slightly across machines.

The check runs 14 Lean files with warnings treated as errors, checks the source for placeholders, audits the axioms of 189 theorem declarations including helper results, and runs five Python scripts. The theorem count is an audit count. It does not represent 189 separate research claims. The transcript contains only standard Lean axioms or empty dependencies. Each file can also be checked separately, for instance with `lean -DwarningAsError=true Conflict.lean`.

## Formal coverage

| File | What Lean checks |
| --- | --- |
| Pointer.lean | Identities for common records, commuting actions and masked reversal |
| Conflict.lean | Obstructed sets and a listing, collisions, and the deletion bound given single-use exclusion |
| Selector.lean | Sharp selector family, covering argument and collision witnesses |
| Tight.lean | Tight sets and order given the lattice hypotheses |
| Fibers.lean | Recognition of local blocks and reconstruction under the stated local hypotheses |
| Calibration.lean | Binary power sums, normalization and uniqueness of a separated match |
| Locality.lean | Extension to a local permutation, parent dependence, the AND counterexample, cut and edge identities |
| Feedback.lean | Three amplitude ratios and the nine-setting obstruction after reducing the two-lab eigenvector equations |
| Dressing.lean | Reversible reparametrization, triangular dependence and related identities |
| Imbalance.lean | Counting the optimal finite matching |
| BoxCount.lean | Counting, gap, equality and the second-size case for finite boxes under the line hypothesis |
| Support.lean | Selected algebraic steps for leakage, localized operations and errors |
| Records.lean | Selected implications for trial vectors and spectral counts |
| Rigid.lean | Exact sparse matrix isolation, vote inequalities and the band budget argument |

The full theorem statements in the PDF have written proofs. The translation to quantum systems, policy counting, entropy submodularity, spectral facts, typicality arguments and the complete Hamiltonian and general feedback arguments involve mathematical steps outside Lean. In particular the nine-setting proof in Lean starts at the separated row equations. It is not a formalization of arbitrary complex Hamiltonians. Read each declaration for its exact hypotheses.

## Computational checks

- experiments.py uses integer arithmetic for the entropy criterion, compares direct orders, tests repetitions and finite field counts, and checks calibration by multiplicity.
- stationary_checks.py checks fragment recovery, protected noncommuting algebras, masked moments and random sector weights.
- locality_checks.py constructs physical matrices including invalid records, checks 27 spectra and four conditional distributions in a separate internal-register model. It also checks the two-parent example.
- records_checks.py checks spectral inequalities on a domain wall model.
- address_checks.py checks the undirected address Hamiltonian and its reduction.

These computations are finite tests of examples. The computed support search enumerates subsets and orders as a cross-check. The faster greedy procedure is proved in Section 7.

## Rebuild the note

The archive includes the figure PDFs. Using a TeX Live installation with the standard LaTeX packages, Latin Modern and microtype, run the following twice for bookmarks.

```bash
pdflatex -no-shell-escape -halt-on-error Stationary_Observers.tex
pdflatex -no-shell-escape -halt-on-error Stationary_Observers.tex
```

Optionally regenerate the three plots first using `python3 figures.py` with Matplotlib 3.10.8 and NumPy. The typicality figure uses the rounded medians printed by stationary_checks.py. Rebuilt PDF metadata may differ. SHA256SUMS refers to the original files.
