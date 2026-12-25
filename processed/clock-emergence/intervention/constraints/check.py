"""Replay with python3 -B check.py. No external packages, all arithmetic exact."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import prod

if not __debug__:
    raise RuntimeError("Run without -O")

sites = range(3)
signs = (-1, 1)
word = tuple(product(signs, repeat=3))
masks = (7, 0, 1)
cells = (1, 2, 4)
r, eta, zeta, lam = F(2, 3), F(9, 10), F(15, 16), F(1, 32)
assert eta*zeta/27 == lam
g = {(i,j): (masks[j] & ~masks[i]).bit_count() for i,j in product(sites, repeat=2)}
h = {(i,k): 3*(i == k)-1 for i,k in product(sites, repeat=2)}
negative = {(w, i): tuple(-s if j == i else s for j,s in enumerate(w))
            for w,i in product(word,sites)}
pins = {(z,u): tuple(3+2*a*b for a,b in zip(z,u)) for z,u in product(word,repeat=2)}


def flip(i, y, a, b, outside, inside):
    z,u,v,t = y
    if a == i and outside:
        t = -t
        if inside:
            v = negative[v,b]
    return negative[z,i],negative[u,i],v,t


def factors(y, a, b, outside, inside, hk):
    z,u,v,t = y
    return (*pins[z,u], 10+9*t*u[a]*outside, 48+15*t*hk*v[b]*inside)


def verify():
    # Accumulate integers with the same denominator for every branch.
    counts, lamps, tau, changed = [defaultdict(int) for _ in range(4)]
    total = 0
    for bit, a, b, k in product(cells,sites,sites,sites):
        outside, inside = int(not masks[a]&bit), int(bool(masks[b]&bit))
        aux = (a,b,outside,inside)
        for y in product(word,word,word,signs):
            z,u,v,t = y
            fs = factors(y,*aux,h[a,k])
            weight = prod(fs)
            assert min(fs)>0
            counts[z,k,u,v] += weight
            tau[z,t] += weight
            total += 1
            for i in sites:
                lamps[z,k,i,v[i]] += weight
                target = flip(i,y,*aux)
                assert target[0] == negative[z,i]
                assert flip(i,target,*aux)==y
                assert factors(target,*aux,h[a,k]) == fs
                if target[2] != v:
                    assert g[i,b] > 0 and target[2] == negative[v,b]
                    changed[z,i,b] += weight
                for j in range(i):
                    assert flip(j,target,*aux)==flip(i,flip(j,y,*aux),*aux)
    assert total == 82944
    base = 27*10*48*3*27*2*64
    for (z,k,u,v),weight in counts.items():
        coeff = sum(h[i,k]*g[i,j]*u[i]*v[j] for i,j in product(sites,repeat=2))
        assert F(weight,base)==F(prod(pins[z,u]),27*3*64)*(1+lam*coeff/3)
    print("82,944 states: commuting involutions, individual factors, affected lamps,"
          " 1,536 marginalized probabilities exact.")

    purities = {}
    for z in word:
        assert sum(tau[z,t] for t in signs)==base
        purities[z]=sum(F(counts[z,k,u,v],base)**2 for k,u,v in product(sites,word,word))
        for i in sites:
            other = negative[z,i]
            assert F(abs(tau[z,1]-tau[other,1]),base)==r*eta*(3-masks[i].bit_count())/9
            for j in sites:
                assert F(changed[z,i,j],base)==F(g[i,j],27)
                distance = F(sum(abs(lamps[z,k,j,v]-lamps[other,k,j,v])
                                 for k,v in product(sites,signs)), 2*base)
                assert distance==lam*2*r*2*g[i,j]/9
    plus = (1,1,1)
    pref = (1+r*r)**3/(3*64)
    q = 2*r/(1+r*r)
    differences=[]
    for i in sites:
        dot = sum(g[i,j]*g[l,j] for l,j in product(sites,repeat=2) if l!=i)
        diff = purities[negative[plus,i]]-purities[plus]
        assert diff == pref*4*lam**2*q**2*dot/9
        differences.append(diff)
    print("Distances, sharp forced lamp disturbance, and changes of purity at all-plus"
          " in mask-size order 3,0,1:", *(str(d) for d in differences))

    n = 0
    for x,y in product(product(signs, repeat=4), repeat=2):
        if all(x[i]*x[i+1]==y[i]*y[i+1] for i in range(3)) and x[0]!=y[0]:
            assert x==tuple(-s for s in y)
            n+=1
    assert n==16
    print("256 matrix-element pairs: all 16 parity-preserving setting changes"
          " require four changed signs on three sites.")


if __name__=="__main__":
    verify()
