"""Simulate reversible order queries directly on raw bit strings or amplitudes.

The route family consists of ALL distinct words from a complete graph.
Use the variant including the root visit. No assumption of an ordered trace
is used when setting up the experiment except for the query under test.
"""
from itertools import permutations,product
import numpy as np

def routes(n):
    for j in range(1,n+1):
        yield from permutations(range(n),j)

def signs(a,x):
    return (-1)**((a&x).bit_count())

def perm(a,b):
    """A permutation of two-bit values carrying character a into character b."""
    for p in permutations(range(4)):
        if p[0]==0 and all(signs(a,x)==signs(b,p[x]) for x in range(4)):
            return np.array(p,dtype=int)
    raise AssertionError

def word():
    # 3 vertex events, 2 bits per register. All 8 input bits enumerated.
    lab=[3,1,2]  # nonzero labels. 3 is the all-ones string
    data=np.array(list(product(range(4),repeat=4))).T
    sign=np.prod([np.array([signs(3,x) for x in row]) for row in data],axis=0)
    assert np.sum(sign==1)==128
    tests=0
    for query in permutations(range(3)):
        labels=dict(zip(query,lab))
        end=query[-1]
        following=dict(zip(query,query[1:]))
        memory_gate={i:perm(3,labels[i]) for i in query}
        carrier_gate={i:perm(labels[i],labels[j]) for i,j in following.items()}
        for p in routes(3):
            carrier=data[-1].copy()
            out=np.zeros(len(carrier))
            for i in p:
                m=memory_gate[i][data[i]]
                carrier ^= m
                if i==end:
                    m,carrier=carrier,m
                    out=np.array([signs(labels[i],x) for x in m])
                else:
                    carrier=carrier_gate[i][carrier]
            # evaluate identity and parity terms independently
            assert out.sum()==0 and np.dot(out,sign)==len(out)*int(query==p)
            tests+=1
    print(f"Full word detector: {tests} tests using all 256 basis inputs per setting")

def adjacent():
    # Carry qubit at bit 0, memory k at bit k+1. Apply gates to columns
    # labelled by input states, then take Born averages at the detector.
    tests=0
    h=np.array([[1.,1.],[1.,-1.]])/np.sqrt(2)
    for n in [3,4]:
        count=2**(n+1)
        ind=np.arange(count)
        parity=np.array([(-1)**i.bit_count() for i in ind])
        cnot={k:ind^((ind>>(k+1))&1) for k in range(n)}
        for i,j,f in permutations(range(n),3):
            bit=1<<(f+1)
            flip=((ind&bit)>0) ^ ((ind&1)>0)
            swap=ind ^ (flip*(bit+1))
            score=1-2*((ind&bit)>0).astype(int)
            for p in routes(n):
                amp=np.eye(count)
                for k in p:
                    if k==j:
                        amp=np.einsum("ab,nbc->nac",h,amp.reshape(-1,2,count)).reshape(count,count)
                    amp=amp[cnot[k]]
                    if k==i:
                        amp=np.einsum("ab,nbc->nac",h,amp.reshape(-1,2,count)).reshape(count,count)
                    if k==f:
                        amp=amp[swap]
                got=(score@(amp**2)) if f in p else np.zeros(count)
                expected=(len(p)==n and p[-1]==f and p.index(j)==p.index(i)+1)
                np.testing.assert_allclose([np.mean(got),got@parity/count],[0.,float(expected)],atol=1e-12)
                tests+=1
    print(f"Adjacency detector: {tests} full matrix simulations at 3 and 4 vertices")

def cost():
    for h in [4,6,8,10]:
        parity=np.array([(-1)**i.bit_count() for i in range(2**h)])
        for s in (0.,.2,.8,1.):
            p=(1+s*parity)/(2**h)
            for k in range(h):
                reduced=p.reshape((2,)*h).sum(axis=k)
                np.testing.assert_allclose(reduced,1/(2**(h-1)))
            def entropy(prob):
                positive=prob[prob>0]
                return -np.sum(positive*np.log2(positive))
            np.testing.assert_allclose(h-entropy(p),1-entropy(np.array([1+s,1-s])/2),atol=2e-13)
    print("Erasing any input bit erases the bias. Entropy identity checked through 10 bits.")

if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Use Python without -O")
    word()
    adjacent()
    cost()
