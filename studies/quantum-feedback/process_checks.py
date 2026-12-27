"""Checks of the two-lab process, independent control tags and repeated use."""
from itertools import product
import numpy as np
from functools import reduce
def kron(*args):return reduce(np.kron,args)
I=np.eye(2);Z=np.diag([1.,-1.]);X=I[::-1]
A=kron(I,Z,Z,I);B=kron(Z,I,X,Z)
W=(np.eye(16)+(A+B)/np.sqrt(2))/4
assert np.allclose(A@B+B@A,0) and np.allclose(2*W@W,W)
T=2*W
def effects(y,obs):return (I+(-1)**y*obs)/2
def game():
    for a,b,h in product(range(2),repeat=3):
        ma=[kron(effects(x,Z),effects(a,Z)) for x in range(2)]
        mb=[kron(effects(y,Z),I/2) if h else kron(effects(y,X),effects(y^b,Z)) for y in range(2)]
        law=np.array([[np.trace(W@kron(u,v)) for v in mb]for u in ma])
        assert np.allclose(law.sum(),1)
        assert np.allclose(law[:,a].sum() if h else law[b].sum(), (2+np.sqrt(2))/4)
        # trace of unnormalized program for each outcome is divided by 2 per input qubit
        assert np.allclose(sum(np.trace(T@kron(u,v)) for v in mb for u in ma)/4,.5)
    print('Two-party game: all eight settings, win probability',(2+np.sqrt(2))/4)
def copies():
    # site order Ai1 Ao1 Bi1 Bo1 Ai2 Ao2 Bi2 Bo2
    linkA=kron(I,Z,I,I,Z,I,I,I)
    linkB=kron(I,I,Z,I,I,I,X,Z)
    values=[]
    for s in (1,-1):
        c=(np.eye(256)+linkA)@(np.eye(256)+s*linkB)/16
        t=np.trace(kron(W,W)@c)
        assert abs(t-(1+s/2))<1e-10
        values.append(float(t))
    print('Copy normalization with joint channels',values)
def complex_test():
    rng=np.random.default_rng(393)
    for _ in range(80):
        def channels():
            z=rng.normal(size=(6,2))+1j*rng.normal(size=(6,2))
            q=np.linalg.qr(z)[0].reshape(3,2,2).transpose(0,2,1).reshape(3,4)
            return q
        u,v=channels(),channels()
        amp=np.stack([T@kron(i,j)/2 for i,j in product(u,v)])
        assert np.isclose(np.linalg.norm(amp)**2,.5)
        assert np.allclose((amp.conj()*amp).sum(axis=1)*2,
            np.array([np.vdot(kron(i,j),W@kron(i,j)) for i,j in product(u,v)]))
    print('80 random complex instrument pairs verified against the response formula.')
if __name__=='__main__':game();copies();complex_test()
