# Causal order in stationary networks

Private companion to Causal_Order.pdf and Bell_Boundary.pdf. The two manuscripts are supplied separately. This archive includes their LaTeX sources, figures, interactive explorer, Lean proofs, executable checks and reference output. OpenAI's ChatGPT contributed to the research, code and text. These arguments need independent review. No experimental implementation or priority claim is implied.

## Where to start

Sections 1–5 of Causal_Order define the experiment. Section 6 classifies the graphs admitting one order. Sections 9b–9d eliminate pure data inputs and quantify the one-bit parity resource. Sections 1–6 of Bell_Boundary test whether the original Bell ring directly defines a process over unrestricted laboratory ports. Sections 7–8 are stability extensions, independent of the exact distance theorem.

Keep these three experiments distinct.

1. Disjoint measurements on a fixed snapshot satisfy every prefix independence law.
2. Independently selectable programs in a family of stationary solutions have responses that can be ordered conditionally on a route. The programs can also be included in one state. The choice of record registers, a boundary and the restrictions on transitions are real assumptions. No laboratory intervention during a pre-existing closed history has been realized.
3. A process tensor is tested against local quantum channels. Its normalization and wiring assumptions go beyond the density operator interpretation. The trace distances in the second paper concern this type of tensor.

The entropy calculation counts the carrier and data memories, excluding marker labels, flags and independent choices. It makes no claim about the energy or entropy of the entire universe.

## Reproduce

From the extracted directory run sha256sum -c SHA256SUMS on Linux or shasum -a 256 -c SHA256SUMS on macOS before any rebuild. The manifest covers the delivered inputs and reference output. It excludes the two separately supplied manuscript PDFs.

The Lean proofs use Init from Lean 4.24.0. No mathlib packages are needed. The Python programs used Python 3.12.16, NumPy 2.3.5 and, only for optional figure regeneration, Matplotlib 3.10.8. The explorer logic test used Node 24.24.0 without extra dependencies.

    bash verify.sh
    node explorer_test.js
    for note in Causal_Order Bell_Boundary
    do
      pdflatex -no-shell-escape -halt-on-error "$note.tex"
      pdflatex -no-shell-escape -halt-on-error "$note.tex"
    done

Use TeX Live with Latin Modern, booktabs, fancyhdr, microtype, hyperref and the packages in shared.tex. The vector figures are included. To regenerate them run python3 figures.py. PDF hashes can depend on toolchain and build date.

Open Order_Explorer.html in a browser with JavaScript enabled. It makes no network requests. The explorer minimizes worst prefix leakage by dynamic programming. For each set of events take the best result after removing one event and then the maximum with the present set's leakage. The Node test exercises embedded JavaScript with simulated controls. Full browser layout was not verified.

## Formal scope

There are 111 named axiom audits in 13 Lean files. They cover parts of the proofs. Of those, 88 require no axioms. The rest use subsets of Lean's standard propositional extensionality, quotient soundness and classical choice. There are no admitted proofs or project-specific axioms. See lean.txt for per-declaration dependencies.

| File | Checked statement or reduction | Boundary of the proof |
| --- | --- | --- |
| Kernel.lean | Propagation solution, uniqueness given input, removal of residual loops, equal weights | Assumes reduction to legal words, connected hops, forbidden anchors and isometric transport |
| RouteSignal.lean | Detector response equals violation of the ordered cut, independence for deterministic machines | Quantum trace preservation and optimization are on paper |
| RouteOrder.lean | Necessary precedence, implication from prefix records, cycles and compatibility | Given route words |
| PathOrder.lean | Conflicting traversals and common rank for triangle and bridge blocks | Graph-to-list reduction is on paper |
| RingBound.lean | Sharp uniform count of order-violating routes using integer ranks and counts | The cut-leakage and nonuniform extensions are on paper |
| ParityDecoder.lean | Character transport under controlled addition, cancellation, query recognition and counts | No quantum operator, entropy or Hamiltonian formalization |
| RecordOrder.lean | Support, downsets, covers and incomparable pairs | Assumes stated closure or support conditions |
| Orientation.lean | Reversal, local polarities, symmetries, discrimination | Given record semantics and integer histograms |
| OperationalCuts.lean | Closure, greedy deletions, forced predecessors and implications | Given probabilities or abstract closed sets |
| UnorientedPorts.lean | Elimination of port assignments and converse encoding | Given the last-site test |
| BellPath.lean | Marked and unmarked path logic and impossibility on a ring | Given port constraints |
| ChargeParity.lean | Binary parity obstruction | Starts from the diagonal channel test equalities |
| CycleWitness.lean | Scalar witness inequality and rigidity for integer masses, hence rational counts after scaling | The operator reduction, real case and optimizer classification are on paper |

## Checks and remaining risks

- hamiltonian_checks.py constructs the full flag and marker Hamiltonian with a carrier qubit and no instrument memories. Exact integer null vectors plus rank certificates modulo a prime prove nullity one in five examples. It tests two deliberately modified Hamiltonians.
- graph_checks.py covers connected labelled graphs through six vertices, rooted at 0 by relabelling symmetry. It optimizes all candidate orders of uniform rings through eight stations.
- clock_checks.py evaluates the one-bit cut detector, interference, layer isometries and the radial sector of the weighted Hamiltonian. It does not certify the full spectral bounds.
- parity_checks.py uses direct classical reversible gates on three-vertex input strings, amplitude calculations for the adjacency test and small entropy checks.
- boundary_checks.py checks witnesses, normalization, biased cuts, marked paths and backward wires. It does not optimize over arbitrary process matrices.
- explorer_test.js checks the client-side calculations in 264 configurations.

Particular independent review targets are the interpretation of the intervention family, preparation costs and stability of the optimal process family. The order tests do not select an absolute time direction.
