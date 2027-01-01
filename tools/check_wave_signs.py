"""Check the one-wave signs in DISCOVERIES.md with exact rational arithmetic.

Run python3 tools/check_wave_signs.py from the repository root. The four
coefficients refer to the ordered products A, B, C, D in the dictionary there.
These are independent transcriptions of the equations, not a Lean replay.
A negative entry on a named vector disproves positivity for that rule.
Positive tests on finitely many vectors do not establish positivity.

Sources: studies/time-gauge/polarized/Entries.lean (pass), check.py (rule),
gr-qc/9705013 (15), Phys. Rev. Lett. 80, 14 (16), Nucl. Phys. B 527, 657 (5.27).
"""

from fractions import Fraction as F
from itertools import product


def entries(s, printed=False):
    """The local recurrence. printed=True selects the 1997 preprint variant."""
    denominator = s * s if printed else s * s - 1
    return tuple(x / denominator for x in (s * (s - 1), s, s - 1, 1))


def long_paper(t):
    """(5.27) before clearing denominators, with t = (v-w)/(i hbar_KS)."""
    r = 1 / t
    return tuple(x / (1 - r * r) for x in (1 - r, r, r - r * r, r * r))


def letter(q):
    """Published (16), q = (v-w)/(i G hbar). Add A to the commutator."""
    h = 1 / (q * q - 1)
    return 1 + 1 / (q + 1), -q * h, -(q + 1) * h, h


def gram(coeff):
    """Vacuum expectation of each T_-^{ab} T_+^{cd}, using (18) and (20)."""
    A, B, C, D = coeff
    return {
        (a, b, c, d): (A * (a == b and c == d) + B * (a == d and c == b)
                       + (C + D) * (b == d and a == c))
        for a, b, c, d in product((1, 2), repeat=4)
    }


def check(s):
    q = -s
    lean = entries(s)
    pre = entries(s, printed=True)
    prl = letter(q)
    assert long_paper(s) == lean
    assert prl == (lean[0] - 2 / (s * s - 1), *lean[1:])

    # The preprint has an unreordered product X on both sides. Swapping
    # row indices a,c exchanges A with B and C with D. Check (15) directly.
    A, B, C, D = pre
    for i, (x, swapped) in enumerate(zip(pre, (B, A, D, C))):
        assert x - (i == 0) == (x - swapped) / (q + 2) - (i == 2) / q

    rules = {"local": lean, "KS negative": long_paper(s),
             "KS positive": long_paper(-s), "PRL": prl, "preprint": pre}
    results = {}
    for name, coeff in rules.items():
        G = gram(coeff)
        for (a, b, c, d), val in G.items():
            assert val == G[c, d, a, b]
            if name == "preprint":
                assert val - (a == b and c == d) == (
                    (val - G[c, b, a, d]) / (q + 2) - (b == d and a == c) / q)
        # T_+^{12}|0> and (T_+^{11} + T_+^{22} - 2)|0>, respectively.
        trace = sum(G[i, i, j, j] - 1 for i, j in product((1, 2), repeat=2))
        results[name] = G[1, 2, 1, 2], trace

    off, trace = s / (s * s - 1), 4 / (s * s - 1)
    assert results["local"] == results["KS negative"] == (off, trace)
    assert results["KS positive"] == (-off, trace)
    assert results["PRL"] == (off, -trace)
    assert results["preprint"] == (1 / s, 0)
    return results


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable exact checks.")
    # s = 2 Re z > 1. Skip s = 2, a pole of the unreordered preprint.
    samples = (F(3, 2), F(5, 2), F(3), F(7, 2), F(4))
    for s in samples:
        results = check(s)
        if s == 4:
            assert results["KS positive"][0] == results["PRL"][1] == F(-4, 15)
            print("z = 2          off-diagonal    centered trace")
            for name, (off, trace) in results.items():
                print(f"{name:15} {str(off):>10} {str(trace):>17}")
    print(f"Passed for {len(samples)} spectral sums and all 16 index choices per rule.")
