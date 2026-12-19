# Can equal ends develop an arrow of time?

A private research package for Jason Adams. The manuscript is Arrow_of_Time.pdf. This bundle includes the source, a copy of the manuscript, the interactive Arrow_Explorer.html, the proof files, numerical checks and their reference outputs. OpenAI's ChatGPT contributed to the derivations, exposition, formalization, software and review. There is no claim of independent peer review, publication priority, experimental evidence or a universal direction of time.

## Short route through the proof

1. Sections 2–3 show why the clock constraint alone lets every seed through and how the entropy difference becomes an order parameter given a separate real selection law.
2. Sections 4–7b prove the ordered regime, the finite-size estimates, the critical limit, and the number of logical cells an observer needs. Those observer lower bounds allow the clock compensation of the indicated logical algebra.
3. Sections 8–8d answer a stronger question for a fragment with no clock at all. Check the parity of an energy-matched exchange. With frequencies 1,1,2 the best single-triple test succeeds 56.4 percent of the time in the limiting example g=0.6. Several triples or a larger collective measurement permit higher accuracy. The order of limits matters.
4. Section 9 gives a monotone entropy density on ordinary two-qubit cells in the limit. Section 9b gives a thermal extension for the orthogonal block code. Section 10 measures the investment in collective order and rules out the same arrow for most uniformly sampled solutions.
5. Sections 12–15c give a different bounded-degree ring construction, known transverse Ising inputs, and a readable information rate for a chosen source. This model has the half-period translation ambiguity. It supplies no claim of new choices arising within a fixed history.
6. Appendices A and B are separate constructions testing whether intermediate readings have to be monotone. B2 gives an exact finite criterion. The appendices use natural logarithms.

The most important limitation is that symmetry determines no designated absolute future. The order parameter is a physical correlation relative to the specified clock, record partition and reversal. A choice of a low-energy or thermal sector remains necessary here. There is no first moment of a global collapse.

## Reproduction

Use Lean 4.24.0 (Init and Std, no mathlib), Python 3.12 with NumPy 2.3.5 and SciPy 1.17.0. Node 24.24.0 tests the interactive logic. Figure regeneration uses Matplotlib 3.10.8 and the figures are also supplied as PDFs. Software version variation can affect the final printed decimals, axiom report ordering or rendering. Run from the extracted directory.

    sha256sum -c SHA256SUMS
    bash verify.sh
    node explorer_test.js
    python3 figures.py
    pdflatex -no-shell-escape -halt-on-error Arrow_of_Time.tex
    pdflatex -no-shell-escape -halt-on-error Arrow_of_Time.tex

On macOS shasum -a 256 -c SHA256SUMS also checks the manifest. The script executes all six Python check programs with warnings as errors and verifies reference output, then compiles every Lean file with warnings as errors and compares its complete axiom reports against lean.txt. The TeX build uses the packages in shared.tex and does not need shell escape. The optional PDF page check uses qa.py, PyMuPDF and Pillow. It writes contact sheets into its working directory.

The browser file works locally, uses no external resources and is self-contained. It illustrates the analytic large-system limit. The two-qubit entropies are from Section 9, the vote distribution from Section 8c, and the cost from Section 10. The control logic was tested in a Node virtual machine with simulated elements. No browser rendering is required for the proof.

## What Lean actually proves

All 101 entries in lean.txt are axiom reports for selected named declarations including lemmas. No custom axiom, admitted proof or native_decide is used. Each file stands alone. The foundation used is a subset of propext, Quot.sound and Classical.choice.

| File | Main scope | Boundary |
| --- | --- | --- |
| Spectra.lean | Coefficient matching, conditional clock rows, partial trace, phase cancellation and equal-weight spectral blocks | The embedding spectrum, logarithm laws and multiplicities are inputs to the entropy reduction |
| Transition.lean | Spin variational estimates, row deficit, contraction through an arbitrary forbidden depth | The trial states, moment, norm and row bounds are derived analytically |
| Chirality.lean | Charge-1,1,2 exchange and invariance of the oriented polynomial | No spectral measurement or convergence statement |
| ResonantParity.lean | Parity on occupation strings, odd obstruction, scaling, opposite-parity construction and three-site lower bound | Sufficiency for an actual branch uses the analytical product limit |
| Observer.lean | Exponential error inequality with and without replacement, integer weights, noisy samples | Probabilities follow by normalization and extension by continuity |
| Gauge.lean | Basis change, Hamiltonian action, path independence and integer weighted counts | No full many-body spectrum |
| Barrier.lean | Exact cut barrier for bounded Hamming changes and a separate support-based variational gap bound | A classical barrier by itself gives no tunneling or thermal lifetime |

The thermodynamic limits, internal quantum discrimination bounds, known periodic Ising formulas, record capacity and full entropy theorems have mathematical arguments in the manuscript. Lean checks the listed reductions. Numerical examples cannot certify those analytic limits.

## Numerical scope

Each program ending in _checks.py has a matching .txt reference. collective_checks.py compares dense operators with a parity-reduced symmetric tridiagonal matrix, checks the two-qubit spectra and approximates the quartic limit. resonance_checks.py enumerates finite multisets and tests phase-averaged product states. thermal_checks.py compares spin sectors with a dense Gibbs state and checks information costs. kink_checks.py implements the local clock ring. grain_checks.py covers clock coarse graining. anchor_checks.py covers the spectator model. model.py holds shared numerical routines. No tables contain experimental measurements.
