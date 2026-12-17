# Lean scope for ring readout

[RingReadout.lean](RingReadout.lean) verifies the scalar and graph part of the exact lower bound. It uses Lean 4.24.0 with its standard library. No Mathlib checkout is needed.

## Reproduce

Run these commands in this directory with Lean installed via elan or the matching standalone release.

```sh
lean --version
lean -DwarningAsError=true RingReadout.lean
```

[lean-output.txt](lean-output.txt) contains the output of the second command using Lean 4.24.0, commit `797c613eb9b6d4ec95db23e3e00af9ac6657f24b`. The file prints the axiom dependencies for all 18 named theorems. The only dependencies reported are propositional extensionality, classical choice and the quotient construction.

## What the checker proves

- `Row` encodes a central amplitude c at which multiplication cancels, two constant-word amplitudes and their normalization with a scale different from two. For the intended complex amplitudes, c is nonzero and the scale is the positive square root of two. Lean uses abstract commutative semiring laws.
- `Square` and `Cube` group local factors by which one of two or three varied bits they miss. In each product all corners except the origin have value c. For the all-ones reference word, the variables indicate flips down from that word. Parity identities force each origin to equal c. The resulting constant amplitudes contradict normalization.
- `Calibrated` assumes that each pair or triple of distinct edge labels lacking a common group would supply such a row and both corner products. The contradiction gives pair and triple intersections. Taking one edge and a witness missing each of its endpoint groups proves that some group touches every edge.
- `cycleEdges` reads a list of station groups in cyclic order. A covering group appears at least ⌈n/2⌉ times. `Merges` starts with n distinct group names and permits one whole-group renaming per link. After r merges a group contains at most r + 1 stations. Together these give `resource_bound`, which concludes r ≥ ⌈n/2⌉ − 1 under the stated hypotheses.
- Two four-station examples check that the algebraic requirements hold for a covering group and fail for the unmerged ring. When a cover exists the missing-intersection tests are vacuous. This does not construct a receiver.

## Mathematical boundary

The manuscript must derive `Calibrated` from physical optimality, including the existence of a nonzero row, local factorization, sector equalities and calibration of proper subsets of edges. Applying the triple test to a physical ring requires at least four stations. The link-to-merge interpretation is also external. The file contains no formal proof of the quantum reduction, the triangle case, the decoding protocol, or any approximate or entropy bound.
