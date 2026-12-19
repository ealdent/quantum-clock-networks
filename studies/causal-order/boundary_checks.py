"""Independent finite examples for Bell_Boundary. No optimization oracle required."""
from itertools import product, permutations
from math import prod
from functools import reduce
import numpy as np


def kron(*xs):
    return reduce(np.kron, xs)


def ket(v):
    return np.outer(v, v.conj())


def close(a, b):
    np.testing.assert_allclose(a, b, atol=2e-11, rtol=2e-10)


def link(d):
    return np.fliplr(np.eye(d)).reshape(-1)/np.sqrt(d)


def tr_out(a, d):
    return np.einsum("ijkj->ik", a.reshape((d,)*4))


def operator_tests():
    for d in range(2, 7):
        vec = link(d)
        p = ket(vec)
        q = np.eye(d*d) - p
        z = p - q/(d*d-1)
        close(tr_out(z, d), 0)
        basis = np.linalg.eigh(q)[1][:,1:]
        for b in basis.T:
            T = np.outer(b, vec.conj())
            A = -tr_out(T,d)/(d-2/d)
            T += q@np.kron(A,np.eye(d))@q
            close(tr_out(T,d), 0)
            close(T@vec,b)
            close(vec@T,0)
            assert np.linalg.norm(T,2) <= 2
    print("Zero-partial-trace witnesses and defect transition matrices checked at d=2..6")


def normalization():
    # On a chain the first input is a fixed number and the last output uniform.
    # Diagonal probabilities are equiprobable over n-1 complementary links
    # and the free last port. Compare with the corresponding closed ring.
    for n, d in product(range(3,6),range(2,5)):
        open_counts = np.zeros([d]*n,dtype=int)
        ring_counts = np.zeros_like(open_counts)
        tot = []
        for out in product(range(d),repeat=n):
            internal = tuple(d-1-k for k in out[:-1])
            port = (0,)+internal
            closed = (d-1-out[-1],)+internal
            open_counts[tuple((i+o)%d for i,o in zip(port,out))] += 1
            ring_counts[tuple((i+o)%d for i,o in zip(closed,out))] += 1
            tot.append(sum(out)+sum(port))
        assert (open_counts==1).all()
        assert ring_counts.max()==d and np.count_nonzero(ring_counts)==d**(n-1)
        close(np.var(tot),(d*d-1)/12)
    print("Open chains have uniform local residues and minimal variance, closed rings fail at n=3..5, d=2..4")


def cuts():
    # Dense matrices for the *entire* link product, not just the defect sector.
    cases=0
    for d,n in ((2,3),(2,4),(3,3)):
        D=d*d
        pe=ket(link(d))
        P=kron(*([pe]*n))
        Z=kron(*([pe-(np.eye(D)-pe)/(D-1)]*n))
        for s in (0.,.3,1.):
            y=(1-s)*np.eye(d)/d+s*ket(np.eye(d)[0])
            Y=np.kron(y, np.eye(d)/d)
            sigma=sum(kron(*(Y if i==j else pe for i in range(n))) for j in range(n))/n
            close(np.vdot(sigma, P),1/D)
            close(np.vdot(sigma, Z),0.)
            v=kron(*([link(d)]*n))
            b=sigma@v-v/D
            close(b@b,s*s*(d-1)/(n*d**4))
            distance=np.abs(np.linalg.eigvalsh(P-sigma)).sum()/2
            assert -1e-12 <= distance-(1-1/D) <= s*s/(n*D*(d+1))+1.e-12
            if s:
                assert distance>1-1/D+1.e-8
            cases+=1
    print(f"Dense ring distance, overlap, witness and polarization bounds passed in {cases} cases")


def marked_path():
    # Test all term products, using only supports. A selected link touches
    # the right port at its tail, the left at its head. Polarize the left end.
    for n in range(2,8):
        orders=[0,0]
        for order in permutations(range(n)):
            rank=[order.index(i) for i in range(n)]
            must_input = [set() for _ in range(n)]
            for term in range(1,1<<(n-1)):
                ports=[(s,b) for i in range(n-1) if term & (1<<i) for s,b in [(i,1),(i+1,0)]]
                last=max(rank[s] for s,b in ports)
                for s,b in ports:
                    if rank[s]==last:
                        must_input[s].add(b)
            if max(map(len,must_input))<=1:
                orders[0]+=1
                if 1 not in must_input[0]:
                    assert order==tuple(range(n))
                    orders[1]+=1
        assert orders==[2**(n-1),1]
    print("All open-chain rank orders checked for 2..7 stations, 2^(n-1) unmarked and 1 marked")


def graph_wire():
    # Expand products of Bell-projector terms for arbitrary directed wires.
    # A nonempty term passes an order iff its latest touched site has no output.
    links=[(i,j) for i in range(4) for j in range(4) if i!=j]
    ntest=0
    for k in range(1,1<<len(links)):
        arcs=[e for idx,e in enumerate(links) if (k>>idx)&1]
        bad=[(i,j) for i,j in arcs if i>j]
        for subset in range(1,1<<len(bad)):
            picked=[e for idx,e in enumerate(bad) if (subset>>idx)&1]
            last=max(max(e) for e in picked)
            assert any(i==last for i,j in picked)
        forward=[(i,j) for i,j in arcs if i<j]
        for subset in range(1,1<<len(forward)):
            picked=[e for idx,e in enumerate(forward) if (subset>>idx)&1]
            last=max(max(e) for e in picked)
            assert all(i!=last for i,j in picked)
        ntest+=1
    print(f"Backward and forward monomial support tests passed for {ntest} labelled digraphs at fixed rank")


if __name__=='__main__':
    if not __debug__:
        raise SystemExit("Run without -O")
    operator_tests()
    normalization()
    cuts()
    marked_path()
    graph_wire()
