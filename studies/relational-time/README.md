# Quantum clock networks — private research notes

These are candidate deductions for Jason Adams, developed with substantial assistance from OpenAI's ChatGPT. The mathematical arguments and programs need independent review. No priority or empirical claim is made. Neither note is a revision of the public manuscript. The comparison in the ring note uses [Paper II at commit 798f4ba](https://github.com/ealdent/quantum-clock-networks/tree/798f4baf68ed0399dd49a2868d88701f0d5bd4fb/papers/ring-readout).

## What to read

- **Relational_Time.tex** develops the generator, conditional dynamics, helper assistance, long paths, label costs, records and a spectral limit for shared histories. Start with Sections 2b and 8b–8d for the time question. The helper and label tasks have different operating rules. The spectral theorem uses orthogonal reading registers and limits how many readings a matrix element can change. It allows controls involving all of the other registers. The extremal family is a construction for this particular model.
- **Ring_Cost.tex** proposes that two and three extra Bell pairs are necessary and sufficient for exact readout on four and five stations. It assumes the covering criterion of Paper II. The argument about long protocols in Sections 3–6 and the odd case in Section 6 deserve particular scrutiny.

## Reproduce

Extract the archive into a directory and run the commands from that directory. For integrity, run `sha256sum -c SHA256SUMS` or `shasum -a 256 -c SHA256SUMS`. The manifest covers the included sources and recorded outputs. The PDFs are supplied separately.

Use pdfLaTeX with the packages named in the two header files, including Latin Modern, microtype, hyperref and standard LaTeX packages.

```bash
for note in Relational_Time Ring_Cost
do
  pdflatex -no-shell-escape -halt-on-error "$note.tex"
  pdflatex -no-shell-escape -halt-on-error "$note.tex"
done
```

The checks were run using Python 3.12.16, NumPy 2.3.5, SymPy 1.14.0 and Lean 4.24.0. Run Python with assertions enabled. Floating-point outputs may vary in the last digits across systems.

```bash
python3 clock_checks.py
python3 path_checks.py
python3 record_checks.py
python3 history_checks.py
python3 ring_algebra.py
lean -DwarningAsError=true StationaryAxes.lean
```

## Coverage

| Program | What it checks |
| --- | --- |
| clock_checks.py | Spin variance and kernel dimensions, finite path and ring information, and two-lab readout formulas |
| path_checks.py | Exact posterior variances, averaged overlaps, finite path bounds and efficiency as the number of copies grows |
| record_checks.py | Three helper measurement settings and the saturating interaction example |
| history_checks.py | Finite-shell equivalence, two-program circuit histories and 342 ground or interior spectral examples |
| ring_algebra.py | Symbolic rank minors and minimum vertex covers for 4 through 13 stations |
| StationaryAxes.lean | Four scalar recurrence results, each with an axiom audit |

The text files contain the corresponding recorded output. Mixed-state nullities test sharp energy using variance. They do not measure the dimension of the space of operators commuting with a mixed state. The checks do not certify the full proofs. In particular the Lean file assumes the recurrences and establishes no claims about operators, measurements, asymptotic limits or physical time.
