# How Long Can a Quantum Clock Hide the Direction of Time?

[Read the paper](direction-window.pdf) · [Try the six-level clock](../../explainer/index.html#direction?lab=delay) · [Inspect the statements](lean/theorems.tsv) · [Verification record](VERIFICATION.md) · [Review the AI contributions](AI-USE.md) · [Check readiness](READINESS.md)

**Private working draft for scientific review.** The manuscript is being prepared for possible consideration by *Quantum*. It has not been submitted. The opening two pages contain the assumptions and main theorems. The proofs can be read without Lean.

## The question

A known source prepares a separate pure state at each requested integer date. A fair coin decides whether the clock has taken steps forward or backward. One unknown unitary changes the basis of every state. Can a single measurement beat guessing for **every** common basis?

In $d\ge2$ dimensions, if any finite schedule works, $2d-1$ consecutive dates suffice. To reach this longest wait, the first $d-1$ states must be orthogonal and the product of overlaps around the first, middle and last dates must have a nonzero imaginary part. Together these two conditions are sufficient. No number of copies from a shorter block can help.

Among such clocks, only the two endpoints and midpoint form an informative triple in the first winning window. The largest possible advantage over one half for three inputs is

$$
 \frac{2}{\sqrt3(d+2)}\left(\frac{d}{d+2}\right)^{d/2}.
$$

Two classes attain it, exchanged by reversal. In six dimensions the optimal triple on dates 0, 5 and 10 reaches **56.09%**. At this first opportunity, a fourth distinct date cannot improve the result. Another copy of one of the three raises success to **57.46%**. A fifth distinct date can improve on three, and the paper gives an explicit test. The optimum using every available port remains open here.

Stationary pairs realize the experiment with fixed local marginals at preparation and a conserving readout. The date labels and a direction convention are supplied. This establishes the detectability of a sign within that model. It leaves the emergence of order itself open.

## Reading and checking

| Pages | Argument | Where to start |
| --- | --- | --- |
| 1–4 | Main results, six-dimensional example and earlier work | [Statement of the theorems](../../explainer/index.html#page/direction/2) · [Prior art](../../explainer/index.html#literature/39) |
| 5–8 | Operational criterion and upper bound, including an alternative proof from algebra chains | [Phase argument](../../explainer/index.html#proof/ClockNetwork.SignWindow.active) · [Real predecessor](../../explainer/index.html#literature/40) |
| 9–11 | Extremal classification and two complete invariants | [Clock criterion](../../explainer/index.html#proof/ClockNetwork.LastWindow.clock) · [Normal form](../../explainer/index.html#proof/ClockNetwork.LastForm.classification) |
| 12–14 | Optimal score, equality, asymptotic limit and stability under the early-zero hypothesis | [Universal bound](../../explainer/index.html#proof/ClockNetwork.LastSignal.universal) · [Extremizers](../../explainer/index.html#proof/ClockNetwork.LastForm.extremizers) |
| 15–16 | Stationary construction, unknown origin, real versus discrete sampling | [Stationary bound](../../explainer/index.html#proof/ClockNetwork.LastSignal.shell_bound) · [Real dates](../../explainer/index.html#proof/ClockNetwork.OddPower.classification) |
| 17, 20–22 | What changes with extra copies or distinct dates | [Repeated date](../../explainer/index.html#proof/ClockNetwork.RepeatDate.universal) · [Minimum number of distinct dates](../../explainer/index.html#proof/ClockNetwork.DateLimit.minimum) |
| 18–19, 23–24 | Scope, open questions, contributions, references | [Limitations](../../explainer/index.html#page/direction/18) · [Research and AI account](AI-USE.md) |

The [offline reader](../../explainer/index.html#direction) includes original TeX, the figure, a searchable bibliography, [64 linked Lean declarations](../../explainer/index.html#library?book=direction&type=lean) and the calculation behind the table. Read the [formalization guide](lean/README.md) for the exact scope of the checks. The [review checklist](READINESS.md) separates independent human work still needed from the automated tests.

## Reproduce the proofs outside this checkout

Extract [direction-lean.zip](direction-lean.zip) into an empty directory. Use Python 3.10+, Git and Lean 4.24.0 with Lake, or Elan with the enclosed toolchain pin. The first run needs internet access for upstream dependencies.

```sh
cd direction-lean
python3 verify.py --cache --fresh
```

The [standalone source](lean/) has its own imports, pinned manifest, checksum inventory and [axiom audit](lean/Audit.lean). The bundle contains project sources only. The other papers and the full clock repository are unnecessary. See [provenance and terms](lean/NOTICE.md).

## Rebuild the paper

Extract [direction-source.zip](direction-source.zip) in a second empty directory. The [manuscript](direction-window.tex) contains its own bibliography. Its only figure is supplied as [vector PDF](clock-window.pdf). Run twice with a current TeX Live installation for cross-references.

```sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error direction-window.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error direction-window.tex
```

Alternatively, `tectonic --untrusted direction-window.tex` runs the required passes and may download TeX resources. To regenerate the figure as well, copy [clock-window.tex](clock-window.tex) to the build directory and compile it first with the same engine. The figure uses TikZ and the standalone class. Only the main manuscript and the prebuilt figure PDF are in the LaTeX archive, so there is one document entry point.

## Checks in the full checkout

From the repository root, run the numerical example with Python and NumPy, without optimization. The [reference output](../formal/check_clock_delay.txt) includes the fixed five-date numerical optimum separately from the proven lower bound. The [two calculations](../../explainer/index.html#emergence/742) use the orbit Gram matrix and the averaged density operator on the input space, respectively.

```sh
python3 studies/formal/check_clock_delay.py
python3 tools/direction_package.py
```

The second command uses the Python standard library to compare the archives, source theorem bodies and inventory with the full project. It follows every named dependency in the parent proof inventory and checks that the package includes it. With PyMuPDF installed, `python3 tools/direction_package.py --pdf studies/direction-window/direction-window.pdf` also verifies section bookmarks, pages for the numbered results and links to the bibliography and external references. Supply the path to a fresh PDF to check a rebuild. This check is local and does not contact citation targets.

For a source revision, update the formal inventory and statement map where necessary, regenerate the affected deliverables, then use `python3 tools/direction_package.py --write` to refresh both archives. Rebuild the [searchable guide](../../explainer/README.md#rebuild-and-check) and recheck the resulting files. Preserve the review status until a human has approved the new version.
