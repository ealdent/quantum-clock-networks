# A two-pair obstruction to optimal phase estimation in quantum networks

**Working draft for verification** by [Jason Adams](https://github.com/ealdent). The mathematical arguments and code were developed with substantial assistance from OpenAI's ChatGPT. See [authorship and AI contributions](AUTHORSHIP.md). Human review is pending.

[Read the proof (PDF)](paper/cycle-obstruction.pdf) · [LaTeX source](paper/cycle-obstruction.tex) · [Scope of the Lean proofs](formal/README.md)

## The question

Each edge supplies two stations with a shared quantum state of fixed total number. Can the stations each retain one clock and simultaneously achieve the best relative phase score available to a joint measurement for every pair?

The draft gives a protocol for trees and two obstruction arguments for cycles. The first uses six configurations on a cycle and an identity for products of local amplitudes. The second considers only two pairs of stations and allows a larger class of measurements.

## Main claim

Take a cycle with no chords in the pure, full-support model of Section 1, with the same positive integer width $D$ on its edges. Choose any two distinct unordered pairs of vertices on this cycle. Write $g,h$ for their first-harmonic contrasts and $\delta_f=M_f-S_f$ for the loss relative to the joint measurement bound. Theorem 5 gives

$$
\delta_g+\delta_h \geq \frac{p}{64D^2}>0,
$$

where $p$ is the smallest positive probability of a sector on the face defined in Section 9, measured in the original input state. Both pairs may use separate phase corrections for each outcome. The bound applies when every measurement effect remains positive under partial transpose on any subset of stations. All outcomes count.

On the balanced two-level triangle, the proposed upper bound on the mean of three separately calibrated scores is approximately **0.591956**. The ceiling for a single chosen pair is approximately **0.603553**. The exact three-pair optimum remains open in this draft.

A [separate AI review](https://github.com/ealdent/quantum-clock-networks/blob/8835d39678aa6f305659e7547bcb3ed81bc3a68c/review/REVIEW.md) reports a numerical estimate of **0.589319** for an upper bound on the mean. It comes from a floating-point optimization over measurements positive under every partial transpose. A rigorous improvement to the analytic bound would require additional work. The review's wrong-edit tests target the [original sources](https://github.com/ealdent/quantum-clock-networks/tree/c8f572b0644eb855971156a6409e100b4a65a2cd), so run those tests on the review branch.

| Manuscript sections | Contents |
| --- | --- |
| 1–2 | Model, joint bound and simultaneous tree protocol |
| 3–4 | Original cycle obstruction and quantitative product argument |
| 5–7 | Triangle example, one-pair construction and repeated copies |
| 8–10 | Measurement formulation, two-pair inequality and all three endpoint arrangements |
| 11–13 | Angular bound, square and triangle examples, and related work |
| 14 | References and limits of the verification |

## Reproduce the checks

Start in this paper’s directory. From the repository root run `cd papers/cycle-obstruction`. All commands below assume that starting directory.

Before rebuilding, verify this paper’s files. Use `sha256sum -c SHA256SUMS` on Linux or `shasum -a 256 -c SHA256SUMS` on macOS. Generated PDFs can vary with the build time and TeX version.

Run the checks with Python 3.10 or later and assertions enabled. The first check uses only the standard library.

```sh
python3 verification/check_certificates.py
```

This enumerates the square and triangle examples and tests the partial-transpose paths for all three endpoint arrangements. For Section 11 it derives each leg from the Section 10 endpoints, checks that the leg flips exactly one calibrated arc, then verifies the multiplicities and the weighted combination of the two inequalities. The reduction to these paths is a mathematical step in the manuscript.

For the numerical tests, use a virtual environment.

```sh
python3 -m venv .venv
. .venv/bin/activate
python -m pip install -r verification/requirements.txt
python verification/network_checks.py
python verification/bound_checks.py
```

- `network_checks.py` checks mixed-link compression and compares the measured moments for all six pairs of a four-station tree with the path products of Theorem 1.
- `bound_checks.py` checks the Section 5 coefficient rounding, substitutes the bound back into the equation for the limiting error and tests the relay scores. For Section 7 it uses one partition of 122 cells for three sectors. It checks completeness on their direct sum, the probability of each outcome and preservation of coherent sector amplitudes. This tests the concentration step on a finite example. The full routing protocol and asymptotic estimate still rely on the written proof.

[Example output](verification/logs/) was generated with Python 3.12.16 and NumPy 2.3.5.

## Lean and manuscript builds

With elan installed, start in this paper’s directory. The [Lake manifest](formal/lake-manifest.json) pins the dependency revisions used in the review. Reserve `lake update` for intentionally refreshing those pins.

```sh
cd formal
lake exe cache get
python3 audit.py
```

The 58 declarations in the two Lean modules cover parts of the original arguments. [The review run](https://github.com/ealdent/quantum-clock-networks/blob/8835d39678aa6f305659e7547bcb3ed81bc3a68c/review/logs/shipped-checks.txt#L25-L32) reproduced the [historical audit extract](formal/historical-lean-log.txt) line for line before printing the final pass summary. The quantum reduction, Theorem 5 and the Section 11 bound have no Lean proof here. See [the formalization notes](formal/README.md) for the assumptions and missing steps.

To build the PDF from this paper’s directory, use pdfLaTeX with the packages listed at the top of the [source](paper/cycle-obstruction.tex). Minimal TeX Live installations may need `tlmgr install fancyhdr microtype` first.

```sh
cd paper
pdflatex -no-shell-escape -halt-on-error cycle-obstruction.tex
pdflatex -no-shell-escape -halt-on-error cycle-obstruction.tex
```
