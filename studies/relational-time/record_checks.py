"""Reproduce the three conditional clock controls and the sharp record example."""
import numpy as np

def projector(v):
    return np.outer(v, v.conj())

def network():
    pair = np.array([0.,1.,1.,0.])/np.sqrt(2)
    # h1,h2 index the rows, a,b label the columns
    psi = np.kron(pair,pair).reshape((2,)*4).transpose(1,2,0,3).reshape(4,4)
    np.testing.assert_allclose(psi.T@psi, np.eye(4)/4)
    I = np.eye(4)
    bplus, bminus = pair, np.array([0.,1.,-1.,0.])/np.sqrt(2)
    for name, basis, corrected, target in [
        ('sign used',[I[0],bplus,bminus,I[3]],True,.25),
        ('which qubit',I,False,0.),
        ('sign erased',[I[0],bplus,bminus,I[3]],False,0.)]:
        total = np.zeros((4,4))
        middle = np.zeros_like(total)
        for j,vector in enumerate(basis):
            out = vector @ psi
            if j == 2 and corrected:
                out = out*np.array([1,-1,1,-1])
            total += projector(out)
            if j in (1,2):
                middle += projector(out)
        np.testing.assert_allclose([np.trace(total), np.trace(middle),
                                    middle[1,2]/.5,total[1,2]],[1,.5,2*target,target],atol=1e-14)
        print(name, 'middle-sector S, all-trial S:',round(middle[1,2]/.5,4),round(total[1,2],4))

def record():
    # hbar = omega = 1. Index is clock level followed by record bit.
    state=np.array([1.,0.,0.,1.,0.,0.])/np.sqrt(2)
    v=np.kron(np.diag([.5,.5,-1]),np.diag([1.,-1.]))
    h=v+np.kron(np.diag([0.,1.,2.]),np.eye(2))
    np.testing.assert_allclose(h@state,.5*state)
    spread=np.sqrt(state@v@v@state-(state@v@state)**2)
    t=np.linspace(0,2*np.pi,1001)
    amplitudes=np.exp(1j*np.outer(t,np.arange(3)))@state.reshape(3,2)
    np.testing.assert_allclose(np.sum(abs(amplitudes)**2,axis=1),1.)
    p=abs(amplitudes.sum(axis=1))**2/2
    np.testing.assert_allclose(p,(1+np.cos(t))/2,atol=1e-14)
    distance=np.ptp(2*np.arcsin(np.sqrt(np.clip(p,0.,1.))))
    np.testing.assert_allclose(distance/(2*np.pi),spread,atol=3e-8)
    print('record probabilities verified, interaction spread',round(spread,5))

if __name__=='__main__':
    network()
    record()
