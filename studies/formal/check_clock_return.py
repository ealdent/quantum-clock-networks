"""Undo a readout, leave a hidden record or random phase, and read again.

Uses the two independently built local gates from check_clock_pairing.py.
Compare channels on *all* input matrix units, then repeat the experiment
on a pair of labs with a range of correlated masks.
"""
from itertools import product

import numpy as np

from check_clock_pairing import energy, law, local_gate, pair, pinch, same, settings


def choi(ops):
    # Vectorization of the Kraus operators gives the entire channel.
    v = np.array([k.ravel() for k in ops])
    return v.T @ v.conj()


def local(first, final, info, coin):
    g = local_gate(first)
    bit = np.arange(8) % 2
    tag = bit * np.where(np.repeat(energy, 2) == 1, info, coin)
    # A reversible controlled copy, then the inverse gate. The copy is
    # the last bit and stays in place during the reversal.
    copy = np.eye(16)[np.arange(16) ^ np.repeat(tag, 2)]
    same(pinch(copy, np.repeat(energy, 4)), copy)
    same(copy @ copy, np.eye(16))
    undo = np.kron(g.conj().T, np.eye(2)) @ copy @ np.kron(g, np.eye(2))
    ks = [undo[r::2, ::4] for r in range(2)]
    kick = g.conj().T @ np.diag(1-2*tag) @ g
    same(choi(ks), choi([np.eye(8)[:, ::2], kick[:, ::2]])/2)
    clean = local_gate(final)[:, ::2]
    results = []
    for r in range(2):
        # The second contact gets a new pointer. Ignore the old one.
        bare = clean[r::2].conj().T @ clean[r::2]
        e = sum(k.conj().T @ np.kron(bare, np.eye(2)) @ k for k in ks)
        same(e, np.eye(4)/2 if info and first != final else bare)
        results.append(e)
    same(sum(results), np.eye(4))
    return results


def joint():
    ops = {bits: local(*bits) for bits in product(range(2), repeat=4)}
    print("16 local settings: hidden copy and hidden random phase agree on all matrix units")
    order = np.arange(16).reshape([2]*4).transpose(0, 2, 1, 3).ravel()
    rho = np.kron(pair(1), pair(1))
    x = np.arange(16) + 1j*np.arange(16)[::-1]**2
    sigma = np.outer(x, x.conj()) / np.vdot(x, x)
    answers = np.empty((4, 4))
    for first, final, m, coin in product(settings, repeat=4):
        a, b = [ops[i] for i in zip(first, final, m, coin)]
        tests = [np.kron(a[r], b[s])[np.ix_(order, order)] for r, s in settings]
        same(sum(tests), np.eye(16))
        # Each pair of answers, including ones with biased single-site results.
        for effect in tests:
            same(pinch(effect, law), effect)
            for source in (rho, sigma):
                same(np.trace(effect @ source), np.trace(effect @ pinch(source)))
        rate = np.trace((tests[0]+tests[3]) @ rho)
        lose = any(k and i != j for i, j, k in zip(first, final, m))
        same(rate, .5 if lose else (.75, .5, .5, .25)[settings.index(final)])
        if final == (0, 0) and coin == (0, 0):
            answers[settings.index(first), settings.index(m)] = rate.real
    print("256 joint settings: every final answer agrees with the same stationary substitution")
    return answers


def infer(p):
    a, b, c, d = p
    return np.array([d-.5, c-d, b-d, a-c-b+d])/(a-.5)


def test_inverse(answers):
    trials = 0
    for counts in product(range(9), repeat=4):
        if sum(counts) != 8:
            continue
        trials += 1
        w = np.array(counts)/8
        p = answers @ w
        same(infer(p), w)
        best = (max(p)+min(p))/2
        same(max(abs(p-best)), (1-w[0])/8)
        d = p-.5
        same(d[0]*d[3]-d[1]*d[2], (w[0]*w[3]-w[1]*w[2])/16)
    assert trials == 165
    print(f"{trials} mask lotteries: inverse, independence test and sharp reversal tolerance verified")
    print("Both copies kept, final setting 00: " + ", ".join(f"{p:.2%}" for p in answers[:, 3]))


if __name__ == "__main__":
    test_inverse(joint())
