# Independent review of the proof, the code and the Lean files

Reviewed: commit `c8f572b` on `main`, on 17 December 2026.
Reviewer: Claude, an AI model made by Anthropic, at the author's request.
This is not human peer review. The repository's statement that human verification is pending still stands.

Nothing that was already in the repository has been changed. Everything added by this review is under `review/`.

## Verdict

**No error was found** in any theorem, in any stated number, or in the code.

- **Theorem 5 holds up.** I re-derived all three endpoint arrangements by hand, and an independent numerical test that does not use the paper's argument agrees with it on every case tried.
- **The Section 11 bound holds up.** The same test gives a slightly smaller value for the quantity it bounds, so the bound is valid and not tight.
- **Everything the repository says can be reproduced does reproduce**: checksums, the Lean audit, the three Python scripts and the PDF.

The limits of this verdict matter as much as the verdict:

- Theorem 5 and Section 11, the two headline results, are not in Lean. For them the evidence is a line-by-line read and numerics on small networks.
- The Lean files are correct for what they state. They state the supporting algebra of Sections 1 to 5, not the main theorem. `formal/README.md` already says this.

## What was reproduced

| Check | Result |
|---|---|
| `sha256sum -c SHA256SUMS` | all 19 files OK |
| Lean toolchain and Mathlib | Lean 4.24.0 and Mathlib `v4.24.0` resolve from `formal/lakefile.toml`, the Mathlib build cache downloads, and both files compile |
| `python3 audit.py` in `formal/` | PASS: 58 theorems and lemmas (49 in `Tree.lean`, 9 in `Cycle.lean`), no `sorry`, only `propext`, `Classical.choice`, `Quot.sound` |
| Audit against `formal/historical-lean-log.txt` | identical, line for line; the fresh run then adds its PASS line |
| Three Python scripts | exit 0 and output byte-identical to `verification/logs/`, on Python 3.10.22 / NumPy 1.26.4, 3.12.16 / 2.3.5 and 3.14.10 / 2.5.5 |
| Same scripts with warnings turned into errors (`python -W error`) | exit 0 with the same output, on all three |
| `pdflatex -no-shell-escape -halt-on-error`, twice | builds, 15 pages, no overfull boxes or undefined references |
| Shipped PDF against a rebuild | same text. All 64 differing runs of extracted text are sum, root, bracket and arrow glyphs that two pdfTeX versions map to text differently |

Log: `logs/shipped-checks.txt`. The audit output is not saved a second time: it is `formal/historical-lean-log.txt` followed by the line `PASS: 58 named theorems and lemmas, 2 modules. No extra axioms reported.`

## Independent test of Theorem 5 and Section 11

File: `independent_checks.py`. Log: `logs/independent_checks.txt`.

Section 9 turns the two-pair problem into a question about one matrix `H`: positive, positive under every partial transpose, and equal to the identity inside each sector. Every such `H` is also realised by a measurement. So the best two-pair score for measurements that are positive under every partial transpose is the maximum of a linear function over that set, which a semidefinite solver can compute. If two pairs could both reach their ceilings, the solver would return the sum of the ceilings.

Each upper bound below is recomputed from the solver's dual matrices, so it does not depend on trusting the solver's status. The arithmetic is floating point, not interval arithmetic.

| Network | Pairs | Arrangement | Sum of ceilings | Best score | Deficit | Paper's bound `p/(64 D²)` | Ratio |
|---|---|---|---|---|---|---|---|
| triangle, balanced, D=1 | (0,1), (1,2) | shared vertex | 1.2071068 | 1.1786384 | 0.028468 | 0.001953 | 14.6 |
| triangle, random weights (3 cases) | (0,1), (1,2) | shared vertex | | | 0.019140 to 0.027445 | 0.000383 to 0.000672 | 35.7 to 58.1 |
| square, balanced, D=1 | (0,1), (1,2) | shared vertex | 1.1035534 | 1.0893192 | 0.014234 | 0.000977 | 14.6 |
| square, balanced, D=1 | (0,1), (1,3) | shared vertex | 0.9785534 | 0.9643192 | 0.014234 | 0.000977 | 14.6 |
| square, balanced, D=1 | (0,2), (1,3) | alternating | 0.8535534 | 0.8255139 | 0.028040 | 0.000977 | 28.7 |
| square, balanced, D=1 | (0,1), (2,3) | nonalternating | 1.1035534 | 1.0664603 | 0.037093 | 0.000977 | 38.0 |
| square, random weights | (0,2), (1,3) | alternating | 0.8208647 | 0.7928694 | 0.027995 | 0.000366 | 76.4 |
| square, random weights | (0,1), (2,3) | nonalternating | 1.0826497 | 1.0467553 | 0.035894 | 0.000366 | 98.0 |
| triangle, balanced, D=2 | (0,1), (1,2) | shared vertex | 1.5840193 | 1.5761307 | 0.007887 | 0.000145 | 54.5 |

Every case is consistent with Theorem 5, and all three endpoint arrangements are covered.

Two caveats on the solver runs. Three of the square solves ended with the status `optimal_inaccurate`; for those rows the recomputed bound is within 4e-7 of the solver's value. The width-2 triangle used a first-order solver, so its "best score" is approximate (smallest eigenvalue -1.7e-7) and its recomputed bound is 1.5761327. Every deficit in the table is taken from the recomputed bound.

For Section 11 on the balanced triangle:

| Quantity | Value |
|---|---|
| Ceiling `M` | 0.603553 |
| Paper's upper bound on the mean of three separately calibrated scores, `M cos(π/16)` | 0.591956 |
| Upper bound from this test | 0.589319 |
| Relay of Section 5 (achievable) | 0.559017 |

The 0.589319 is half the two-pair optimum in the first row above. The mean of three scores is the mean over the three choices of two pairs, so it cannot exceed that. Adding the constraints that link the three pairs, exactly as Section 11 uses them, does not lower it further. Whether 0.589319 can be reached by local operations is not known.

The script first checks its own conventions on cases with known answers:

- The Section 5 relay, simulated from its Kraus operators, gives 0.5580127 with jointly consistent corrections and √5/4 with one calibration per pair.
- The one-pair protocol of Theorem 3 on the triangle, built as 16 product Kraus operators, reaches `M` exactly.
- Without the partial-transpose constraints the program returns `2M`. With one pair it returns `M`.
- The symmetry reduction used to keep the program small gives the same optimum as the unreduced program.

## Do the shipped checks fail when they should?

File: `mutation_checks.py`. Log: `logs/mutation_checks.txt`.

Each case makes one wrong edit to a temporary copy of a script or Lean file and expects the check to reject it.

- **Python:** 11 of 14 edits are rejected. The 3 that survive are findings 2a to 2c below.
- **Lean:** all 7 edits are rejected. They include replacing a proof by `sorry`, weakening the orthogonality hypothesis, loosening a norm bound from 1 to 2, and dropping the nonnegativity hypothesis of the tree theorem. A rejected edit shows the proof uses that hypothesis or constant. It does not show the edited statement is false.
- **Non-vacuity:** `NonVacuity.lean` builds one concrete instance of `Relational.Tree` (two stations, one balanced two-level link), discharges every hypothesis of `tree_synchronization` for it, and evaluates the conclusion to 1/2, the ceiling for that network. So the tree theorem is not true for an empty reason.

## The written proof, section by section

"Checked" means I followed every step and redid the arithmetic.

| Section | Claim | Status |
|---|---|---|
| 1 | Mode bound `S_g ≤ M_g` and the pure-state formula | checked |
| 2 | Theorem 1, tree protocol | checked; also in Lean from scalar hypotheses, and in `network_checks.py` on a four-station star |
| 3, 4 | Theorem 2, steps 1 to 3 and the `3 ≤ 5/2` contradiction | checked; step 3 is `cycle_obstruction` in Lean |
| 4 | Quantitative bound (2) | checked: `1 − 0.03 − 0.061208 = 0.908792 ≥ 0.9`, the Hölder step and the final constant |
| 5 | Triangle bound `< 0.602370` | checked: `E = 16 Σ(M − S_i)`, coefficients 2.0598 ≤ 2.1 and 1.4596 ≤ 1.5, final value 0.6023697 |
| 5 | Relay values 0.5580127 and √5/4, and optimality within the relay family | checked; simulated; the Jensen step is in Lean |
| 6 | Theorem 3, one pair on a series-parallel network | checked by reading; simulated on the balanced triangle only |
| 6 | Cycles of length at least four with unequal widths; the (1,1,D) triangle | checked by reading |
| 7 | Theorem 4, both directions | checked by reading; not simulated |
| 8 | Reduction between clocks and separable measurements, both directions | checked |
| 9 | Theorem 5 setup, equation (3), the face argument | checked |
| 10 | Three endpoint arrangements: `√2 ≤ 8b`, `6b`, `8b` | checked: every digit word decoded, every swap and inserted point followed, every leg matched to a tested flip |
| 11 | `π/2 ≤ 6a + 2b`, `π/2 ≤ 2a + 6b`, tangent at `π/16` | checked: leg counts over the six orderings, weights `(3√2 − 1)/16` and `(3 − √2)/16` for the positive combination |
| 12 | Square: determinant `2 − √2`, rank 5 against 4. Triangle filter with success 1/4 | checked |
| 13 | The optimal unrestricted seed `F` | checked |

## Findings

There are no blocking issues. The notes below are optional, none affects correctness, and they are ordered by how much they matter.

Suggested fixes are in [issue 1](https://github.com/ealdent/quantum-clock-networks/issues/1), with tested code for its items 1 to 3. It numbers the fixable findings 1 to 6: its item 1 is finding 2a here, item 2 is 2b with 2d, item 3 is 2c, item 4 is finding 3, item 5 is finding 5 and item 6 is finding 6.

**1. The headline results rest on the written proof alone.**
Lean covers finite algebra for Sections 1 to 5, starting from scalar hypotheses. `check_certificates.py` covers the combinatorial skeleton of Section 10 (which words, which swaps, how many flips), not the reduction that leads to it. The repository says both things plainly.

**2. Three checks cannot fail, and one covers less than the text.**

- a. `bound_checks.py` prints the Section 5 bound 0.6023697 and never compares it with anything. I checked the value by hand.
- b. In `bound_checks.concentration()` the line `assert_allclose(np.sqrt(lam[chosen])*coeff, np.sqrt((b-a)/K))` restates the definition of `coeff` on the line above it.
- c. In `check_certificates.check_angles()` the leg lists for Section 11 are typed in by hand and only their totals over the six orderings are counted. Relabelling a leg leaves the totals unchanged. The five terms themselves are derived, so the gap is only in which angle each leg is called.
- d. `concentration()` tests the conversion inside one sector. Section 7 also needs the step that announces one subset per sector with identical probability across sectors. That step is not tested. I checked it by hand.

**3. Two computations in `network_checks.py` support nothing in the manuscript.**
The "Fisher upper" column for the star and the whole "stationary two-qubit link and its positive partial transpose" block use Fisher information, which the paper never mentions. They pass. The README calls the second "a separate partial-transpose example".

**4. Both bounds are loose, which is worth saying in the text.**
On the cases above the true deficit is 15 to 100 times the guaranteed `p/(64 D²)`. For Section 11 the paper proves 0.591956 where the relaxation gives 0.589319. The paper already says the exact optimum is open.

**5. Reproducibility.**

- `lake update` writes `formal/lake-manifest.json`, which is neither committed nor ignored, so the tree becomes dirty. The resolved revisions are in `logs/lake-manifest.json`.
- `shasum` is not on the default path on every Linux system. `sha256sum -c SHA256SUMS` is equivalent.
- A minimal TeX installation needs the `fancyhdr` and `microtype` packages added.

**6. Wording.**
In the quantitative paragraph of Section 4, "the phase accumulated around the full loop" must mean all `L` unit steps from the all-zero to the all-`D` assignment. Section 3 uses "loop" for one increment per edge, which differs when `D > 1`. The term `3ε/2` in the same paragraph could be `ε/2`. The bound is valid as written.

**7. Citations.**
All 18 arXiv identifiers resolve to the works named. I checked nine specific pointers against the PDFs, and each is where the paper says: Glasser et al., Lemma 5; Spee and Kraft, Observation 2; Develin and Sullivant, Section 2.1; Abiuso et al., (S56) and (S57); Boreiri et al., (B38); Horvat et al., (C10) to (C15); Macchiavello, (7) to (15); Marvian and Spekkens, Propositions 4 and 5; Sekatski et al., (14) to (17). Two small notes: Abiuso et al. call their ring generalisation a sketch, and Develin and Sullivant's Section 2.1 is the triangle case (general cycles are in their Section 3.1).

## Not verified

- No machine-checked proof of Theorem 5 or Section 11 exists here or in this review.
- The numerical test covers the triangle at widths 1 and 2 and the square at width 1. Larger cases were not run.
- Theorem 4's protocol and Theorem 3 beyond the balanced triangle were read, not simulated.
- The step from the quantum description to the scalar hypotheses of the Lean theorems was compared by reading. It is not formalized.
- Priority and novelty were not assessed. I checked that the cited works say what the paper says they say, not whether other work already contains these results.

## How to rerun

```sh
# the repository's own checks
sha256sum -c SHA256SUMS
python3 verification/check_certificates.py
python verification/network_checks.py && python verification/bound_checks.py   # need numpy
(cd formal && lake update && lake exe cache get && python3 audit.py)

# the review's additions
python -m pip install -r review/requirements.txt
python review/independent_checks.py --d2     # without --d2 the width-2 triangle, by far the largest case, is skipped
python review/mutation_checks.py --lean      # needs lake on PATH and the Mathlib build from the step above
```

`mutation_checks.py` is written against the sources at `c8f572b`. It edits exact source text, so it stops with an assertion once a line it targets has been changed. `independent_checks.py` does not read the repository's code.

## Versions used

Lean 4.24.0 with Mathlib `v4.24.0` (`f897ebcf72`). Python 3.12.16 with NumPy 2.3.5, SciPy 1.18.1, CVXPY 1.9.4, Clarabel 0.11.1 and SCS 3.3.2 for the review scripts. pdfTeX 1.40.29 from TeX Live 2026.
