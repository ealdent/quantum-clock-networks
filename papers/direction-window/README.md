# How Long Can a Quantum Clock Hide the Direction of Time?

**Paper III · Working draft for verification** by [Jason Adams](https://github.com/ealdent). Independent human review is pending.

[Read the paper](release/direction-window.pdf) · [Download the LaTeX and figure](release/direction-source.zip) · [Download the standalone Lean project](release/direction-lean.zip) · [Check the files](release/SHA256SUMS) · [Authorship and AI contributions](AUTHORSHIP.md) · [Licences and citation](#licences-and-citation)

## How long can the sign stay hidden?

In six dimensions, a clock can hide the direction of its step through dates **0 to 9**, however many independent copies the observer gets from those dates. At date 10, one copy each from **0, 5 and 10** suffices. For the best such clock the optimal guaranteed success probability with these three inputs is **56.09%**.

Each labelled input is prepared separately. A fair coin selects a known unitary step or its inverse. One unknown unitary acts on every input. The reader chooses one joint measurement that must beat guessing for every common change of basis.

In dimension $d\ge 2$, if any finite schedule works, then $2d-1$ consecutive dates suffice. Put $t=d-1$ and $F_k=\langle x,U^k x\rangle$. The wait is this long exactly when

$$
 F_k=0\quad(1\le k<t),\qquad
 \operatorname{Im}(F_t^2\,\overline{F_{2t}})\ne 0.
$$

For these clocks only the endpoints and midpoint make an informative triple in that window. Within it the sharp three-input advantage over one half is

$$
 \frac{2}{\sqrt{3}(d+2)}\left(\frac{d}{d+2}\right)^{d/2}.
$$

Reversal exchanges the two maximizing classes. A fourth distinct date in the window cannot improve the three-input optimum. Repeating one of the three dates can. In dimension at least three, five distinct dates suffice to improve it. The best measurement using the entire window remains open here.

The restriction on dates matters. On the same six-level clock, waiting for **0, 10 and 20** raises the optimal success probability to **58.28%**. The [numerical checks](verification/check_clock_delay.py) compare exact rational signals with matrix powers.

A stationary bipartite source with fixed local marginals and a conserving joint measurement realizes the experiment. The observer receives labelled dates and a direction convention. Deriving temporal order itself remains a separate problem.

## From the paper to the proofs

The first two pages give the assumptions and main theorems. The [statement index](formal/theorems.tsv) maps 145 Lean results to the paper. The [inventory](formal/inventory.tsv) gives their exact locations and axiom sets.

| Pages | Question | Selected Lean proofs |
| --- | --- | --- |
| 5–8 | When can one measurement work in every basis? | [Frame criterion](formal/Direction/Orbits.lean#L822-L828) · [Window bound](formal/Direction/Window.lean#L596-L598) |
| 9–11 | Which clocks wait longest? | [Exact criterion](formal/Direction/Classification.lean#L664-L673) · [Earlier repetitions](formal/Direction/Classification.lean#L727-L732) · [Normal form](formal/Direction/Uniqueness.lean#L635-L647) |
| 12–14 | How large is the first three-input signal? | [Universal optimum](formal/Direction/Bounds.lean#L514-L524) · [Both maximizers](formal/Direction/Uniqueness.lean#L793-L803) · [Stability under exact zeros](formal/Direction/Transfer.lean#L269-L293) |
| 15–16 | What changes for stationary sources or real delays? | [Stationarity](formal/Direction/Realization.lean#L546-L551) · [Unknown start](formal/Direction/Transfer.lean#L41-L55) · [Real delays](formal/Direction/Delays.lean#L474-L481) |
| 17, 20–22 | Which extra inputs help? | [Repeat a date](formal/Direction/Repeated.lean#L1083-L1099) · [No gain from four distinct dates](formal/Direction/Minimum.lean#L258-L273) · [Minimum distinct dates](formal/Direction/Minimum.lean#L302-L305) · [Five-date gain](formal/Direction/Five.lean#L959-L974) |

The [unrestricted threshold](formal/Direction/Scope.lean#L46-L53) allows arbitrary binary effects. The [optimal three-input projector](formal/Direction/Scope.lean#L114-L131) works for every frame and conserves the sum of three copies of any local Hamiltonian. Two examples in the same file isolate the need for detectability in Lemma 6 and maximal delay in Theorem 3.

Pages 4 and 8 explain the relationship to earlier bounds on algebra chains and a related real gate. Pages 18–19 distinguish the formal claims from the paper arguments and discuss open questions, contributions and limitations.

## Licences and citation

These terms apply to the original contributions to Paper III, to the extent the contributors hold the relevant rights.

| Material | Licence |
| --- | --- |
| Manuscript PDF, LaTeX, TikZ source, figure, written derivations and explanatory documentation | [Creative Commons Attribution 4.0 International](paper/CC-BY-4.0.txt) (`CC-BY-4.0`) |
| Lean definitions and proofs, build configuration, theorem inventories, Python verification code and numerical experiments | [Apache License 2.0](formal/LICENSE) (`Apache-2.0`) |

The licence follows the material in each archive. The [standalone notice](formal/NOTICE.md) credits the earlier construction and identifies third-party dependencies, which retain their own terms.

For the mathematical results, cite Jason Adams (2026), *How Long Can a Quantum Clock Hide the Direction of Time?* Working draft, Paper III in *Quantum clock networks*. When using the formalization, please also cite the **Lean verification package, version 0.1.0**. The draft year identifies this working version.

[Both BibTeX entries](paper/CITATION.bib) are included in each archive. The [Citation File Format record](formal/CITATION.cff) identifies the software and names the paper as the preferred citation. For attribution, link to the [project](https://github.com/ealdent/quantum-clock-networks) and [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) and indicate any changes to reused manuscript material.

## Reproduce the results

Download the four files in [release/](release/). In that directory use `sha256sum -c SHA256SUMS` on Linux or `shasum -a 256 -c SHA256SUMS` on macOS. These digests check consistency with the supplied manifest. They carry no independent signature.

### Lean

Extract [direction-lean.zip](release/direction-lean.zip) in an empty directory. The project needs Python 3.10+, Git, Lean 4.24.0 with Lake, and an internet connection for the pinned dependencies on first use. Elan can select the toolchain automatically.

```sh
cd direction-lean
python3 verify.py --cache --fresh
```

See the [standalone instructions](formal/), [axiom audit](formal/Audit.lean) and [verification record](verification/). The proof bundle contains its own sources and build files. It needs no other paper or repository checkout.

### Manuscript

Extract [direction-source.zip](release/direction-source.zip). The [manuscript](paper/direction-window.tex) includes its bibliography. The [vector figure](paper/clock-window.pdf) is supplied alongside its [TikZ source](paper/clock-window.tex). With a suitable TeX Live installation run

```sh
cd direction-source
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error direction-window.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error direction-window.tex
```

To regenerate the figure, compile `clock-window.tex` first. Tectonic can also run the required passes with `tectonic --untrusted direction-window.tex`. The PDF bytes depend on the engine, fonts and build metadata.

### Numerical examples

From this paper's directory, use an isolated Python environment with NumPy installed.

```sh
python3 -m pip install -r verification/requirements.txt
python3 -W error verification/check_clock_delay.py
```

The [example output](verification/logs/check_clock_delay.txt) includes the six-level probabilities, a comparison of two matrix calculations and two generators with identical integer steps. These finite checks complement the proofs.
