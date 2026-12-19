"""Anonymous-address gap checks. Needs NumPy; no graph package or random data."""
import os
os.environ["OPENBLAS_NUM_THREADS"] = "1"
from itertools import combinations, permutations, product
import numpy as np


def laplacian(n, edges):
    lap = np.zeros((n, n))
    for i, j in edges:
        lap[i,i] += 1
        lap[j,j] += 1
        lap[i,j] -= 1
        lap[j,i] -= 1
    return lap


def split_h(n, edges):
    words = list(product(range(n), repeat=n))
    idx = {word: i for i, word in enumerate(words)}
    k = len(words)
    swap = np.zeros((k, k))
    bad = np.zeros(k)
    for w, row in idx.items():
        for i,j in edges:
            v = list(w)
            v[i],v[j] = v[j],v[i]
            bad[row] += w[i] == w[j]
            swap[row,row] += 1
            swap[row,idx[tuple(v)]] -= 1
    omega = np.array([len(set(w))==n for w in words], dtype=float)
    assert np.allclose(swap@omega,0) and np.allclose(bad*omega,0)
    return swap, np.diag(bad)


def pair_h(n, edges):
    pairs = list(combinations(range(n),2))
    vs = list(map(set,pairs))
    allowed = set(edges)
    adjacent = np.diag([p in allowed for p in pairs]).astype(float)
    links = [(i,j) for i,j in combinations(range(len(pairs)),2)
             if tuple(sorted(vs[i]^vs[j])) in allowed]
    return laplacian(len(pairs),links),adjacent


def is_transitive(n,edges):
    images = {p[0] for p in permutations(range(n))
              if all(tuple(sorted((p[i],p[j]))) in edges for i,j in edges)}
    return len(images)==n


def secular(lambdas):
    lo,hi = 0.,lambdas[0]
    for _ in range(75):
        mid = (lo+hi)/2
        if np.sum(mid/(2*lambdas-mid)) > 1:
            hi = mid
        else:
            lo = mid
    root = (hi+lo)/2
    assert 1-1e-8 <= root*np.sum(1/lambdas) <= 2+1e-8
    return root


def run():
    ngraphs, checks, symmetric = 0,0,0
    for n in range(2,5):
        all_edges = list(combinations(range(n),2))
        for m in range(n-1,len(all_edges)+1):
            for edges in combinations(all_edges,m):
                eig = np.linalg.eigvalsh(laplacian(n,edges))[1:]
                if eig[0] < 1e-8:
                    continue
                ngraphs += 1
                transitive = is_transitive(n,edges)
                symmetric += transitive
                nu = secular(eig)
                S,P = split_h(n,edges)
                L2,A = pair_h(n,edges)
                for alpha,beta in [(1.,2.),(.8,3.),(2.,.1)]:
                    hs = np.linalg.eigvalsh(alpha*S+beta*P)
                    pair_min = np.linalg.eigvalsh(alpha*L2+beta*A)[0]
                    assert abs(hs[0]) < 1e-8 and hs[1]>0
                    assert abs(hs[1]-min(alpha*eig[0],pair_min))<1e-8
                    assert hs[1]+1e-8 >= min(alpha,beta/2)*nu
                    if transitive:
                        assert hs[1]-1e-8 <= max(alpha,beta/2)*nu
                    checks += 1
    assert ngraphs==43
    print(f'Addresses: {ngraphs} connected labeled graphs, {symmetric} transitive, {checks} full-spectrum tests.')
    for n in (5,8,10,14):
        ring = [(i,i+1) for i in range(n-1)]+[(0,n-1)]
        dense = list(combinations(range(n),2))
        for E,known in [(ring,4*(1-np.cos(np.pi/n))),(dense,2.)]:
            L2,A = pair_h(n,E)
            pair = np.linalg.eigvalsh(L2+2*A)[0]
            nu = secular(np.linalg.eigvalsh(laplacian(n,E))[1:])
            assert abs(nu-known)<1e-8 and abs(pair-nu)<1e-8
    print('Addresses: 8 further cycle and complete-graph reductions agree with the secular equation.')


if __name__=='__main__':
    run()
