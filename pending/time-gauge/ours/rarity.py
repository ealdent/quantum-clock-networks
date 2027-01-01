"""Random divisions of one universe (2n clocks with two levels, n quanta): how well do the clocks agree?
A random change of description that keeps the energy makes the state a random vector of its energy level."""
import itertools, math, random
random.seed(1)
for N, R in ((4, 20000), (6, 10000), (8, 4000), (10, 1500)):
    n = N // 2
    S = list(itertools.combinations(range(N), n)); T = {c: k for k, c in enumerate(itertools.combinations(range(N), n - 1))}
    J = [[T[s[:q] + s[q + 1:]] for q in range(n)] for s in S]
    def agreement(x):
        y = [0j] * len(T)
        for k, v in enumerate(x):
            for t in J[k]: y[t] += v
        return sum(abs(v) ** 2 for v in y) / N ** 2 / sum(abs(v) ** 2 for v in x)
    first = agreement([1.0] * len(S))
    c = [agreement([complex(random.gauss(0, 1), random.gauss(0, 1)) for _ in S]) for _ in range(R)]
    print(f"N={N} levels={len(S)} first division {first:.3f} | average {sum(c)/R:.4f}, exact {n/N**2:.4f}, bound {1/N:.3f} | share with c>=1/4 {sum(v >= .25 for v in c)/R:.5f}, bound {min(1, 4/N):.2f} | largest {max(c):.3f}")
    assert abs(sum(c) / R - n / N ** 2) < 0.002 and sum(v >= .25 for v in c) / R <= 4 / N
