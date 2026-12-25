"""Independent small finite checks with rational arithmetic. No pip packages."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import prod

if not __debug__:
    raise RuntimeError("Assertions are required")

n = 3
labs = tuple(range(n))
signs = (-1, 1)
triples = list(product(signs, repeat=n))
orders = list(permutations(labs))
pairs = list(combinations(labs, 2))
subsets = [s for k in range(1, n) for s in combinations(labs, k)]
effects = [(i,s) for i in labs for s in subsets if i not in s]
r = F(2, 3)
gamma = F(1, 48)
tilt = F(1, 5)


def tv(p,q):
    return sum(abs(p[k]-q[k]) for k in p.keys() | q.keys())/2


def marginal(law, S, clock=True):
    sm = defaultdict(F)
    for (c,v), weight in law.items():
        sm[(c if clock else None, tuple(v[j] for j in S))] += weight
    return sm


def analyze(experiment):
    """All full settings, atomic marginals, allowed single flips, then all ranks."""
    assert set(experiment) == set(triples)
    assert all(sum(z.values()) == 1 and min(z.values()) >= 0 for z in experiment.values())
    assert all(marginal(z, ()) == {(-1, ()): F(1,2), (1, ()): F(1,2)}
               for z in experiment.values())
    found = set()
    for i,s in effects:
        for x,z in experiment.items():
            other = experiment[tuple(-b if j==i else b for j,b in enumerate(x))]
            assert marginal(z,s,False) == marginal(other,s,False)
            if marginal(z,s) != marginal(other,s):
                found.add((i,s))
    legal = [q for q in orders if all(any(q.index(i)<q.index(j) for j in s) for i,s in found)]
    return found, legal


def field(x,u):
    return prod(1+r*xx*uu for xx,uu in zip(x,u))/8


def coeff(u,v):
    # B0, B01, B02, B12. Counting both directions independently.
    return (sum(u[i]*v[j] for i in labs for j in labs if i!=j),) + tuple(
        u[i]*v[j]-u[j]*v[i] for i,j in pairs)


def vec(order):
    return (1,) + tuple(1 if order.index(i)<order.index(j) else -1 for i,j in pairs)


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def pointer(q):
    """Three-dimensional shell with parity split 1+2.
    Hermitian star matrices use real and imaginary entries of two arms.
    Operator norm of star(w) is Euclidean length(w); Tr star(w)star(z)=2 w.z.
    We use unnormalized basis matrices and rescale for rational entries.
    """
    assert dot(q,q) <= 4  # contrast star(q)/2
    hidden = {}
    for u,v in product(triples,repeat=2):
        w = coeff(u,v)
        assert gamma**2 * dot(w,w) < F(1,9)  # I/3 + gamma star(w) positive
        hidden[u,v] = gamma*dot(q,w)
    return {x: {(c,v):sum(field(x,u)*(1+c*hidden[u,v]) for u in triples)/16
                for c,v in product(signs,triples)} for x in triples}


def copied(q):
    """All four signs, plus a tie key, can be copied before selecting a reader."""
    # Integrate out all 32 pointer labels for each latent setting and report.
    micro = defaultdict(F)
    for u,v in product(triples,repeat=2):
        for bits in product(signs,repeat=5):
            score = dot(bits[:4],q)
            c = bits[4] if score==0 else (1 if score>0 else -1)
            val = (1+gamma*dot(bits[:4],coeff(u,v)))/256
            assert val > 0
            micro[u,c,v] += val
    return {x: {(c,v):sum(field(x,u)*micro[u,c,v] for u in triples)
                for c,v in product(signs,triples)} for x in triples}


def test_readers():
    for order in orders:
        q = vec(order)
        calculated = {x:{(c,v):(1+gamma*r*c*dot(q,coeff(x,v)))/16
                         for c,v in product(signs,triples)} for x in triples}
        assert calculated == pointer(q)
        for z in (calculated,copied(q)):
            response, legal = analyze(z)
            assert legal == [order]
            assert response == {(i,s) for i,s in effects if any(order.index(i)<order.index(j) for j in s)}
    for family in (copied,pointer):
        assert analyze(family((1,0,0,0))) == (set(effects),[])
        assert analyze(family((0,0,0,0))) == (set(),orders)
    print("All 6 rankings unique on request, both three-level and 5-bit copied readers.",
          "Common-coordinate readout permits none, hidden readout permits all.")


def test_group():
    # Every subset of the 9 independent Walsh coordinates. Check all 512 possibilities
    # directly by summing the kernel over the omitted bits. Scaling is immaterial.
    columns = []
    for i,s in effects:
        columns.append({(j,t,sign): sum(prod(v[k] for k in s) for v in triples
                             if tuple(v[k] for k in t)==sign and i==j)
                         for j,t in effects for sign in product(signs,repeat=len(t))})
    for mask in product((0,1),repeat=len(effects)):
        chosen = [e for e,a in zip(effects,mask) if a]
        actual = {(i,s) for i,s,v in columns[0] if
                  sum(w*col[i,s,v] for w,col in zip(mask,columns)) != 0}
        assert actual == {(i,s) for i,s in effects if
                          any(i==j and set(t)<=set(s) for j,t in chosen)}
    print("All 512 three-site group selections match the upward closures.")


def test_sweep():
    for count in range(2,13):
        w = list(range(count))
        past = [tuple(w)]
        for i in range(1,count):
            for j in range(i):
                pos = w.index(i)
                assert w[pos-1]==j
                w[pos-1],w[pos]=i,j
                # p is the maximal possible target for a newly violated condition.
                assert all(t.index(v)<t.index(i) for t in past for v in range(j,i))
                assert w.index(i)<w.index(j)
                past.append(tuple(w))
        assert w==list(reversed(range(count)))
        k = 1 + count*(count-1)//2
        assert len(set(past))==k
        assert (count-1)**2//2 < k <= count**2//2
    print("Insertion sweep and dimension threshold checked for 2–12 sites.")


def test_tilts():
    # Exact noisy contraction, including rows with non-uniform normalizers.
    for m in range(1,7):
        words = list(product(signs,repeat=m))
        for uniform in (False,True):
            raw = [1 if uniform else (1+3*j)%7+1 for j in range(len(words))]
            p = {v:F(a,sum(raw)) for v,a in zip(words,raw)}
            delta = F(1,2)
            D = {v:delta*p[v]*prod(v) for v in words}
            weighted, zsum, mx = F(0),F(0),F(0)
            for a in words:
                K = {v:prod((1+tilt*x*y)/2 for x,y in zip(v,a)) for v in words}
                z = sum(K[v]*p[v] for v in words)
                dif = abs(sum(K[v]*D[v] for v in words))/z
                zsum += z
                weighted += z*dif
                mx = max(mx,dif)
            assert zsum == 1 and mx >= weighted >= delta*tilt**m
            if uniform:
                assert weighted == mx == delta*tilt**m
    print("Sharp tilt bound through six targets, including nonuniform controls.")


def test_graph():
    # Verify the inverse column directly, without using a Laplacian solver.
    g = (18,7,3,2,3,7)
    assert [3*g[j]-g[(j-1)%6]-g[(j+1)%6] for j in range(6)] == [40,0,0,0,0,0]
    K = [F(z*z,sum(a*a for a in g)) for z in g]
    kappa = sum((-1)**j*a for j,a in enumerate(K))
    assert K[0]==F(27,37) and kappa==F(20,37)
    lam = F(1,4)
    path = ((0,1),(1,2))
    def joint(x):
        return {(m,v):(1+lam*r*(-1)**m*sum(x[i]*v[j] for i,j in path))/48
                for m in range(6) for v in triples}
    def see(x,receiver=None,position=False):
        z = defaultdict(F)
        for (m,v),p in joint(x).items():
            if receiver is not None:
                p *= 1+tilt*v[receiver]
            for a in range(6):
                z[(-1)**a,v] += p*(K[(a-m)%6] if position else int(m==a))
        assert sum(z.values())==1
        return z
    for idx in (None,0):
        assert analyze({x:see(x,idx) for x in triples})[1]==[labs]
        assert analyze({x:see(x,idx,True) for x in triples})[1]==[labs]
    x0,x1 = (-1,-1,-1),(1,-1,-1)
    for position, scale in ((False,1),(True,kappa)):
        p,q = [see(x,None,position) for x in (x0,x1)]
        assert tv(marginal(p,(1,)),marginal(q,(1,)))==lam*r*scale
        p,q = [see(x,1,position) for x in (x0,x1)]
        assert tv(marginal(p,()),marginal(q,()))==lam*r*scale*tilt
    print("Six-ring link: guess 27/37, parity factor 20/37. Biasing the second lab",
          "changes clock TV by 1/30 (pointer) or 2/111 (position).")


def check_hidden_record():
    matrix = []
    for i in range(3):
        j = (i+1)%3
        minus = (-1,-1,-1)
        plus = tuple(1 if t==i else -1 for t in labs)
        row = []
        for rank in [(0,2,1),(1,0,2),(2,1,0)]:
            z = pointer(vec(rank))
            row.append(marginal(z[plus],(j,))[(1,(1,))]-marginal(z[minus],(j,))[(1,(1,))])
        matrix.append(row)
    assert matrix == [[F(i==j,72) for j in labs] for i in labs]
    print("3 x 3 response matrix is exactly I/72, excluding a complete hidden basis copy.")


def cells():
    # All sets of three distinct masks drawn from a three-cell ground set.
    # Independent derivations: membership, cardinality, directed-response constraint.
    from collections import Counter
    from itertools import permutations as perms
    cases = Counter()
    for B in perms(range(8), 3):
        g = {(i,j):(B[j]&~B[i]).bit_count() for i,j in perms(labs,2)}
        legal = [order for order in orders if
                 all(not w or order.index(i)<order.index(j) for (i,j),w in g.items())]
        chain = all(B[i]&B[j] in (B[i],B[j]) for i,j in pairs)
        assert len(legal) == int(chain)
        cases[chain]+=1
        if chain:
            i,j,k = legal[0]
            assert g[i,k]==g[i,j]+g[j,k]==(B[i]^B[k]).bit_count()
            assert sorted(labs,key=lambda i:B[i].bit_count()) == [i,j,k]
    assert cases == {True:108,False:228}, cases
    print("336 ordered triples of masks: 108 with one legal order, 228 with none.")

    # Construct unnormalized Gibbs weights by summing over physical cells.
    # Labels 0,1,2 have masks of sizes 3,0,1 (chronology 1,2,0).
    B = (7,0,1)
    g = {(i,j):(B[j]&~B[i]).bit_count() for i,j in permutations(labs,2)}
    lam = F(1,32)
    def energy(u,v,k):
        return sum(sum((int(i==k)-F(1,n))*u[i] for i in labs if not B[i]&bit)
                   * sum(v[j] for j in labs if B[j]&bit) for bit in [1,2,4])
    base = {(u,v,k):(1+lam*energy(u,v,k))/(n*8)
            for u,v,k in product(triples,triples,labs)}
    assert min(base.values())>0
    # Alternative pair-interaction Hamiltonian. The central selector has no
    # graph as an input. The two addresses and the cell are independent.
    eta,zeta=F(9,10),F(15,16)
    assert eta*zeta/(3*n*n)==lam
    for (u,v,k),direct in base.items():
        sm = F(0)
        for cell,i,j,tau in product((1,2,4),labs,labs,signs):
            f = 1 + eta*tau*u[i]*int(not B[i]&cell)
            g1 = 1 + zeta*tau*v[j]*(int(k==i)-F(1,n))*int(bool(B[j]&cell))
            assert f>0 and g1>0
            sm += f*g1
        assert sm/(3*n*n*2*n*8) == direct
    print("Pairwise stationary construction exactly matches all 192 latent weights.")
    data = {x:{(k,v):sum(field(x,u)*base[u,v,k] for u in triples)
               for k,v in product(labs,triples)} for x in triples}
    assert all(sum(z.values())==1 for z in data.values())
    assert all(marginal(z,()) == {(i,()):F(1,3) for i in labs} for z in data.values())
    assert all(marginal(z,labs,False)=={(None,v):F(1,8) for v in triples} for z in data.values())
    # An alternative central source with one address. At unit fidelity
    # its setting dependence equals the accessible remote distance.
    # Noisy leaves give strictly positive pair factors with the same data.
    expected = [F(0),F(1,36),F(1,54)]
    for fidelity in (F(1), F(9,10), F(99,100)):
        center = {}
        noisy = defaultdict(F)
        for k,v in product(labs,triples):
            a = [lam*(int(k==i)-F(1,n))*sum(g[i,j]*v[j] for j in labs if i!=j)
                 /fidelity for i in labs]
            spare = (1-sum(map(abs,a)))/n
            assert spare>0
            for i in labs:
                w=abs(a[i])+spare
                center[k,v,i]=(w,a[i])
            for u in triples:
                pre = sum(center[k,v,i][0]+u[i]*a[i] for i in labs)/(n*8)
                assert pre>0
                for y in triples:
                    noisy[u,y,k]+=pre*prod((1+fidelity*y[j]*v[j])/2 for j in labs)
        assert noisy==base
        laws = {x:{(k,v,i):(w+r*x[i]*a)/(n*8) for (k,v,i),(w,a) in center.items()}
                for x in triples}
        assert all(min(z.values())>0 and sum(z.values())==1 for z in laws.values())
        for i in labs:
            remote = tuple(j for j in labs if j!=i)
            for x in triples:
                y = tuple(-b if j==i else b for j,b in enumerate(x))
                observed=tv(marginal(data[x],remote),marginal(data[y],remote))
                assert observed==tv(data[x],data[y])==expected[i]
                assert fidelity*tv(laws[x],laws[y])==observed
    print("Sharp hidden-source distances 0, 1/36, 1/54. Three fidelities reproduced",
          "all 192 weights each and matched 72 single-switch comparisons.")
    for group in subsets:
        law = {}
        for x,z in data.items():
            sm = defaultdict(F)
            for (k,v),p in z.items():
                sm[k in group,v] += p
            law[x] = sm
        E = set()
        for i,s in effects:
            for x,z in law.items():
                other = law[tuple(-b if l==i else b for l,b in enumerate(x))]
                if marginal(z,s)!=marginal(other,s):
                    E.add((i,s))
        assert E == {(i,s) for i,s in effects if any(g[i,j] for j in s)}
        assert [o for o in orders if all(any(o.index(i)<o.index(j) for j in s)
                for i,s in E)] == [(1,2,0)]
    # Infer each gain and the unknown label correspondence from single flips,
    # then predict all 4 withheld multi-flip settings without using hidden u.
    x0 = (-1,)*3
    def moment(x,j,k):
        return sum(3*p*v[j] for (c,v),p in data[x].items() if c==k)
    estimated, anchors = {},{}
    for i,j in permutations(labs,2):
        x = tuple(1 if k==i else -1 for k in labs)
        diff = [moment(x,j,k)-moment(x0,j,k) for k in labs]
        if max(diff):
            anchors[i] = diff.index(max(diff))
        estimated[i,j]=(max(diff)-min(diff))/(2*lam*r)
    assert estimated==g and anchors=={1:1,2:2}
    for x in triples:
        if x.count(1)<2:
            continue
        for (k,v),p in data[x].items():
            assert p == data[x0][k,v]+sum(data[tuple(1 if j==i else -1 for j in labs)][k,v]
                           -data[x0][k,v] for i in labs if x[i]==1)
    # The unordered distance on masks independently recovers these same gaps.
    for i,j in pairs:
        assert g[i,j]+g[j,i]==(B[i]^B[j]).bit_count()
    print("Simultaneous static model: 6 nonconstant binary readouts, one common order.",
          "All 96 withheld probabilities across 4 multi-switch settings matched.")


if __name__ == "__main__":
    test_readers()
    test_group()
    test_sweep()
    test_tilts()
    test_graph()
    check_hidden_record()
    cells()
