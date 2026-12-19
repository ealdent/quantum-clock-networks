# When do consistent interventions constrain time?

Private working note prepared with AI assistance, 18 December 2026.
No release, independent review, or claim of priority. All datasets are synthetic.

## First pass through the paper

Read the cover, Sections 5–6b for the dimension result, 12–13 for the static counterexample, 15–18 for the quantum constraint and the stationary network, and 19 for the open question. Reading the complete note is necessary to assess assumptions. The assumptions on a laboratory in Sections 1–3 are deliberately stronger than being a subsystem of a stationary state.

## Reproduce

The bundled PDF is ready to read. To run the mathematics and numerical checks, use Lean 4.24.0 with its standard library, Python 3 with NumPy, and Bash. No Mathlib download or network access is needed once those are installed. The file lean-toolchain tells elan which Lean release to select. If using a separate toolchain, set LEAN to the absolute path of its lean binary.

    bash verify.sh

The saved run is in verification.txt. The uploaded version has 147 theorem declarations, counting helpers, across nine standalone Lean files. All named theorems have an axiom report. An extra audit covers the finite mass definition. Lean's usual logical axioms are allowed. No admitted goal is used. The proofs have explicit hypotheses. The files are independent, with no claim that a final Lean theorem composes all modules.

To reproduce the paper use a TeX Live installation with Latin Modern, geometry, fancyhdr, microtype, hyperref, AMS fonts and standard LaTeX packages. The figures are included as vector PDFs. To regenerate them run python3 figures.py with Matplotlib and NumPy installed. Build twice for bookmarks.

    pdflatex -no-shell-escape -halt-on-error Temporal_Dimension.tex
    pdflatex -no-shell-escape -halt-on-error Temporal_Dimension.tex

The hashes in SHA256SUMS cover the delivered files before regeneration. Run sha256sum -c SHA256SUMS before editing or rebuilding. PDF metadata and platform font differences can change bytes.

## Formal boundary

- Order.lean proves the order criteria for joint effects, thresholds and forced comparisons. Listing order in that file is latest first.
- Feedback.lean treats rational weights, finite arrays, rectangular events and a signed sum yielding failed normalization. It assumes the trial descriptions. It does not derive what the observer can implement from a quantum state.
- Separation.lean proves quiet boundaries and the existence of a separating cut with a given abstract schedule and open witness boxes. The topological dimension input is supplied as a hypothesis to the abstract last step.
- Intervals.lean proves the interval-gap construction under ordered mass hypotheses and instantiates finite positive weighted sums. The countable series, closure facts, real topology and infinite order compactness are written arguments.
- Mobility.lean proves finite open-patch intersections, pullback and the endpoint-count argument. The topology of the configuration spaces is handled on paper.
- Static.lean treats register copies, the matrix trace identity and the optimum for static simulation of a classical readout. The quantum extension is in Appendix C.
- Rank.lean treats minors, errors, orientation and local differential algebra, with derivative data supplied.
- Balance.lean proves the entropy algebra and sharp equality conditions. The channel correspondence and entropy inequalities are mathematical inputs.
- Forest.lean proves the equivalence of a legal listing and eventual termination at a loose port. The bond-to-channel argument, determinant and resistance formulas are in the paper.

There is no formalization of all of topology, quantum physics, or the appendices. The literature links in the PDF identify background results and near neighbors, not proof of originality.

## Numerical work

- checks.py compares direct orders against obstruction criteria, evaluates parity feedback by exact rational enumeration, checks approximations, reconstructs hidden correlations and evaluates the qubit costs.
- quantum_checks.py checks random isometries and reset examples, then independently enumerates forests and compares to matrix formulas.
- equilibrium_checks.py tests the strong-field coefficients, graph distances and inversions in Appendix A.
- fronts_checks.py tests the finite two-copy and harmonic bounds in Appendix B.

The floating-point checks can depend slightly on the platform. The transcript was produced with Lean 4.24.0, Python 3.12 and NumPy 2.3.5.
