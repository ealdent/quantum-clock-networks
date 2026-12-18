# The entanglement cost of phase readout on a ring

**Paper II · Working draft for verification** by [Jason Adams](https://github.com/ealdent). [Manuscript (PDF)](paper/ring-readout.pdf) · [LaTeX source](paper/ring-readout.tex) · [Lean scope](formal/) · [Authorship and AI contributions](AUTHORSHIP.md)

## What does it cost to reach the joint score?

Put one balanced entangled pair on each edge of a ring. Each station imprints an unknown phase on both of its qubits. All stations must report the neighboring phase differences in a single run. The score is the mean cosine of the angular error on each edge, under a uniform prior. The measurement may consume the probes. Local controls use agreed bases and classical communication is free.

[Paper I](../cycle-obstruction/) studies the obstruction without auxiliary entanglement. Here the resource is the number $R_N$ of **additional** ideal Bell pairs shared before the experiment and isolated from the signals. For $N$ stations, the proposed bounds for simultaneous attainment of the joint score $M_N$ are

$$
M_N=\frac12+(\sqrt2-1)2^{1-N},\qquad
\lceil N/2\rceil-1\le R_N\le N-2 .
$$

For three stations one extra pair is necessary and sufficient. The exact cost for general larger rings remains open here.

The paper distinguishes two questions that give different design constraints.

- **Which stations must be able to act together?** With unrestricted joint operations inside fixed groups, one group must touch every sensing edge, and that is sufficient. The smallest possible largest group has $\lceil N/2\rceil$ stations. On a six-station ring, stations 1, 3 and 5 can form that group. Stations 1, 2 and 3 cannot if the others are isolated.
- **How many Bell pairs implement the measurement?** Connecting a group gives a lower bound. Free joint operations inside that group are an extra assumption. The upper bound uses a concrete teleportation protocol.

The local parity strategy already attains $1/2$. For $N\ge4$, Theorem 3 gives a lower bound of approximately $0.442796N-1$ extra Bell pairs to recover at least 95% of the remaining improvement in the mean score. The improvement itself shrinks exponentially. For a fixed absolute tolerance of 0.001 in mean cosine, zero extra pairs suffice for every ring with at least ten stations.

Theorem 3 uses a bound on five vectors associated with two edges whose endpoint blocks are disjoint. Section 9 constructs vectors that attain this bound under the stated positivity constraints. The example establishes sharpness for that step alone. A full measurement must satisfy additional constraints.

## Guide to the arguments

| Sections | Result |
| --- | --- |
| 1–3 | Charge sectors, joint optimum, explicit decoder, loss identity and a finite representation for arbitrary measurable reports |
| 4–5 | Exact group criterion, auxiliary pair count, classical routing of quantum messages and the triangle case |
| 6 | Quantitative loss when only a limited number of extra Bell pairs are available |
| 7 | A lower bound on the sum of initial entanglement entropies for independent pure auxiliary links |
| 8–9 | Four-symbol code interpretation, relation to earlier work and verification limits |
| Appendix A | Two extensions of the same signal measurement and why one rank test leaves the four-station cost open |

## Reproduce the checks

From the repository root, run `cd papers/ring-readout`. Start each command block below in that directory. Check the files before rebuilding. Use `sha256sum -c SHA256SUMS` on Linux or `shasum -a 256 -c SHA256SUMS` on macOS.

The Python programs use the standard library with Python 3.10 or later. The [example outputs](verification/logs/) were generated with Python 3.12.16.

```sh
python3 verification/check_readout.py
python3 verification/check_resources.py
```

- [check_readout.py](verification/check_readout.py) compares every triangle teleportation branch with the unrestricted receiver at all 16 quarter-turn settings. Reversing the estimate sign gives a zero-score negative control. It checks sector weights through 12 stations, whole-word probabilities through six and the partial-transpose steps used in Sections 5–6. It also evaluates the five-vector example, checks its invariance under partial transpose on the four words and independently computes the loss from the vectors. It compares both receivers at phase settings outside the quarter-turn grid.
- [check_resources.py](verification/check_resources.py) tests all 26,434 partitions for four through nine stations. It compares endpoint allocations with the missing-block obstruction, counts multiplicities on both cubes and checks the incidence and intersection bounds used to combine the pair deficits. It also tests 64 restrictions of joint measurement effects for the entropy argument, with two different completions outside the signal span.

The partial formalization uses Lean 4.24.0 and its standard library. With that toolchain available, run

```sh
cd formal
lean -DwarningAsError=true RingReadout.lean
```

[The formalization notes](formal/README.md) explain the 18 checked theorems and two examples. Lean starts from the calibrated scalar relations. Deriving those relations from the quantum measurement is a written argument. The triangle, construction, error bound, entropy bound and decoding results also rely on the manuscript. Finite checks cannot prove optimality for arbitrary protocols.

## Build the manuscript

Use a TeX Live installation with the packages listed in the [source](paper/ring-readout.tex).

```sh
cd paper
pdflatex -no-shell-escape -halt-on-error ring-readout.tex
pdflatex -no-shell-escape -halt-on-error ring-readout.tex
```

PDF metadata and fonts may vary by build environment. The source links to the reviewed revision of Paper I. No publication priority or independent human validation is claimed.
