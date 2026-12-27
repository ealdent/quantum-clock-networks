"""Independent clock, relay, and variational checks. Run python pathcheck.py.

The path has n vertices. Site and edge bits are numbered from 0 here.
All partition sums, moments, and trial energies are exact (integers or
fractions). Sparse eigenvalues, where computed, are numerical estimates
for the legal propagation block, not for other sectors of the physical model.
"""
import argparse
from fractions import Fraction as Q
import json
import math

import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import eigsh


def check(condition, note):
    if not condition:
        raise AssertionError(note)


def scaled_partitions(n, numerator, denominator, w):
    """Return denominator**k Z_k for k=0..n, with activity numerator/denominator.

    The three states end in a hole, a singleton, or a run of length >=2.
    The first directed edge of a run has two choices. Extending one has
    total weight 1+w after summing over alignments.
    """
    hole, one, many = 1, 0, 0
    totals = [1]
    for _ in range(n):
        hole, one, many = (denominator * (hole + one + many),
                           numerator * hole,
                           numerator * (2 * one + (1 + w) * many))
        totals.append(hole + one + many)
    return totals


def clocks(n):
    """Yield each activity set with each orientation of its occupied bonds."""
    for mask in range(1 << n):
        bonds = mask & (mask >> 1)
        right = bonds
        while True:
            yield mask, right
            if not right:
                break
            right = (right - 1) & bonds


def check_relay(n, mask, right, left):
    """Choose one linear extension, then follow uniquely tagged carriers."""
    data = list(range(n + 1))
    active = mask
    while active:
        incoming = ((right << 1) | left) & active
        sources = active & ~incoming
        check(sources, "cycle in path clock")
        bit = sources & -sources
        j = bit.bit_length() - 1
        data[j], data[j + 1] = data[j + 1], data[j]
        active ^= bit
        right &= ~bit
        left &= ~(bit >> 1)
    return data[n] == 0, data[0] == n


def block_spectrum(weights, edge_list, trial, quotient):
    """Cross-check the exact Rayleigh quotient with a sparse projector sum."""
    u, v = np.array(edge_list).T
    wt = np.asarray(weights, dtype=float)
    p = wt[u] / (wt[u] + wt[v])
    q = wt[v] / (wt[u] + wt[v])
    b = -np.sqrt(p * q)
    size = len(weights)
    mat = coo_matrix((np.r_[q, p, b, b], (np.r_[u, v, u, v], np.r_[u, v, v, u])),
                     shape=(size, size)).tocsc()
    ground = np.sqrt(wt / wt.sum())
    f = np.array(trial) * ground
    check(np.linalg.norm(mat @ ground) < 1.e-12, "parallel section")
    check(math.isclose((f @ (mat @ f)) / (f @ f), float(quotient),
                       rel_tol=1.e-7, abs_tol=2.e-14), "projector expectation")
    vals, vecs = eigsh(mat, k=3, sigma=-1.e-11, which="LM",
                       v0=np.random.default_rng(37).normal(size=size), tol=1.e-12)
    err = max(np.linalg.norm(mat @ vecs[:, i] - vals[i] * vecs[:, i])
              for i in range(3))
    check(abs(vals[0]) < 1.e-12 and 0 < vals[1] < float(quotient) + 1.e-13,
          "spectral variational inequality")
    check(err < 1.e-9, "spectral residual")
    return {"legal_block_first_positive_estimate": float(vals[1]),
            "max_three_eigenpair_residual": float(err)}


def path(n, spectrum=True):
    """a=w=n. One copy of a normalized projector per allowed transition."""
    k = n - 5
    # The paper uses 1-based J = {3,...,n-3}.
    central = range(2, n - 3)
    selected = sum(1 << i for i in central)
    all_right = (1 << (n - 1)) - 1
    states = list(clocks(n))
    idx = {h: i for i, h in enumerate(states)}
    weights, trial, edges = [], [], []
    holes = [0] * (n - 1)
    full = to_right = to_left = 0
    for mask, right in states:
        left = (mask & (mask >> 1)) ^ right
        aligned = (right & (right >> 1)).bit_count() + (left & (left >> 1)).bit_count()
        mass = n ** (mask.bit_count() + aligned)
        weights.append(mass)
        # Treat a single missing endpoint as a sink and two as a zero.
        plus = right | (mask & ~(mask >> 1))
        minus = left | ((mask >> 1) & ~mask)
        trial.append((plus & selected).bit_count() - (minus & selected).bit_count())
        forward, backward = check_relay(n, mask, right, left)
        check(forward == (right == all_right) and backward == (left == all_right),
              "carrier reached opposite end on the wrong orientations")
        to_right += mass * forward
        to_left += mass * backward
        full += mass * (mask == (1 << n) - 1)
        for i in central:
            if not (mask & (3 << i)):
                holes[i] += mass

    z = scaled_partitions(n, n, 1, n)
    check(len(states) == scaled_partitions(n, 1, 1, 1)[-1], "clock count")
    check(sum(weights) == z[n], "clock partition")
    check(full == 2 * n**n * (n + 1)**(n - 2), "full orientations")
    check(to_right == to_left == n**(2 * n - 2), "monotone mass")
    check(sum(m * f for m, f in zip(weights, trial)) == 0, "zero mean")
    moment = sum(m * f * f for m, f in zip(weights, trial))
    check(moment >= k * k * (to_right + to_left), "trial variance")
    for i in central:
        check(holes[i] == z[i] * z[n - i - 2], "two-hole factorization")
        check(Q(holes[i], z[n]) <= 2 * Q(n + 1, n)**(n - 2) / (n*n*(n+1)**4),
              "two-hole upper bound")

    # Accumulate exact Dirichlet energy in three ratio classes.
    grouped = {n: 0, n*n: 0, n**3: 0}
    indegree = [0] * len(states)
    for u, (mask, right) in enumerate(states):
        for j in range(n):
            bit = 1 << j
            if mask & bit:
                continue
            # The activated vertex is a sink. Its left bond, if present,
            # now points right. The right bond has its right-pointing bit 0.
            v = idx[mask | bit, right | (mask & (bit >> 1))]
            indegree[v] += 1
            edges.append((u, v))
            ratio, rem = divmod(weights[v], weights[u])
            check(rem == 0 and ratio in grouped, "local weight ratio")
            diff = trial[v] - trial[u]
            changed = sum(i in central and not (mask & (3 << i))
                          for i in (j - 1, j))
            check(diff * diff <= 2 * changed, "two-hole energy support")
            grouped[ratio] += weights[u] * diff**2
    check(indegree.count(0) == 1 and indegree[0] == 0, "connected clock")
    energy = sum(Q(total * ratio, 1 + ratio) for ratio, total in grouped.items())
    check(0 < energy <= 4 * sum(holes), "energy estimate")
    quotient = energy / moment
    upper = 4 * Q(sum(holes), k*k*(to_right + to_left))
    finite_bound = 8 * Q(n + 1, n)**(3*n-4) / (k*n*n*(n+1)**4)
    check(quotient <= upper <= finite_bound, "finite-size bound")
    result = {"n": n, "clocks": len(states), "sink_additions": len(edges),
              "full_probability": full / z[n], "each_direction": to_right / z[n],
              "variance": moment / z[n], "energy": float(energy / z[n]),
              "trial_exact": str(quotient), "trial": float(quotient),
              "n7_trial": float(n**7 * quotient), "two_hole_bound": float(upper),
              "analytic_bound": float(finite_bound),
              "simplified_bound": 8 * math.exp(3) / (k*n*n*(n+1)**4)}
    if spectrum:
        result.update(block_spectrum(weights, edges, trial, quotient))
    return result


def weak_activation(n, d):
    """a=d/(n+1), w=n. All sums are integers before the final division."""
    p, q = d.numerator, d.denominator * (n + 1)
    total = scaled_partitions(n, p, q, n)[-1]
    full = 2 * p**n * (n + 1)**(n - 2)
    one_way = p**n * n**(n - 2)
    if n <= 8:
        independent = 0
        for mask, right in clocks(n):
            left = (mask & (mask >> 1)) ^ right
            m = mask.bit_count()
            k = (right & (right >> 1)).bit_count() + (left & (left >> 1)).bit_count()
            independent += p**m * q**(n-m) * n**k
        check(independent == total, "weak activation recurrence")
    if d <= 1:
        check(q**n <= total <= 8 * q**n, "low activation partition")
    else:
        check(total >= full * sum((j+1) / d**j for j in range(min(n-1, 12))),
              "single run lower bound")
    # null denotes floating underflow, not a zero-probability event.
    return {"n": n, "full": full / total or None, "each_direction": one_way / total or None,
            "log_full": math.log(full) - math.log(total)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--skip-spectrum", action="store_true",
                        help="Keep the exact checks only. Full sparse solves may use 1 GB.")
    args = parser.parse_args()
    table = []
    for d in (Q(1, 2), Q(1), Q(6, 5), Q(2), Q(3), Q(10)):
        limit = float(max(Q(0), 1 - 1/d)**2)
        table.append({"d": str(d), "full_limit": limit,
                      "each_direction_limit": limit / (2*math.e),
                      "series": [weak_activation(n, d) for n in (8, 20, 100, 500, 2000)]})
    print(json.dumps({"strong_activity_alignment_a_w_n": [path(n, not args.skip_spectrum)
                                                        for n in range(6, 12)],
                      "weak_activity_d_over_n_plus_one": table},
                     indent=2, allow_nan=False))


if __name__ == "__main__":
    main()
