# A two-pair obstruction to optimal phase estimation in quantum networks

**Working draft for verification** by [Jason Adams](https://github.com/ealdent). The mathematical arguments and code were developed with substantial assistance from OpenAI's ChatGPT. See [authorship and AI contributions](AUTHORSHIP.md). Independent review is pending.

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

| Manuscript sections | Contents |
| --- | --- |
| 1–2 | Model, joint bound and simultaneous tree protocol |
| 3–4 | Original cycle obstruction and quantitative product argument |
| 5–7 | Triangle example, one-pair construction and repeated copies |
| 8–10 | Measurement formulation, two-pair inequality and all three endpoint arrangements |
| 11–13 | Angular bound, square and triangle examples, and related work |
| 14 | References and limits of the verification |

## Reproduce the checks

Run commands from the repository root with Python 3.10 or later and assertions enabled. The first check uses only the standard library.

```sh
python3 verification/check_certificates.py
```

This enumerates the square and triangle examples, tests the partial-transpose paths for the three endpoint arrangements and checks the angular multiplicities. The reduction to those paths is a mathematical step in the manuscript.

For the numerical tests, use a virtual environment.

```sh
python3 -m venv .venv
. .venv/bin/activate
python -m pip install -r verification/requirements.txt
python verification/network_checks.py
python verification/bound_checks.py
```

The network tests include a four-station tree, mixed links and a separate partial-transpose example. The bound tests cover the Section 5 estimate, phase relays and finite concentration examples. Section 11 gives a tighter triangle estimate, checked separately by `check_certificates.py`. [Example output](verification/logs/) was generated with Python 3.12.16 and NumPy 2.3.5.

## Lean and manuscript builds

With elan installed, use the pinned Lean and Mathlib versions in [formal/](formal/).

```sh
cd formal
lake update
lake exe cache get
python3 audit.py
```

The 58 declarations in the two Lean modules cover parts of the original arguments. The [historical audit extract](formal/historical-lean-log.txt) comes from an earlier run. The quantum reduction, Theorem 5 and the Section 11 bound still require independent verification. See [the formalization notes](formal/README.md) for the assumptions and missing steps.

To build the PDF with a standard TeX Live installation, start in the repository root.

```sh
cd paper
pdflatex -no-shell-escape -halt-on-error cycle-obstruction.tex
pdflatex -no-shell-escape -halt-on-error cycle-obstruction.tex
```

To verify the files as distributed, run `shasum -a 256 -c SHA256SUMS` at the repository root before rebuilding. Generated PDFs can vary with the build time and TeX version.
