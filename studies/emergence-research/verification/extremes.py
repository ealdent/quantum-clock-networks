"""Asymmetric regimes of the joint derivative and ceiling construction, 120 digits."""
import mpmath as mp

mp.mp.dps = 120
pi = mp.pi


def trial(k, delta, eps):
    d = min(delta, mp.mpf(".5"))
    z = d/(2*k*eps)
    B = 2*pi*k**2/d + pi/(2*eps) + 16*pi*k**2 + mp.mpf(".01")
    s = pi/B
    P, y = [], []
    for j in range(1,k+1):
        lo, hi = mp.mpf(0), pi/2
        for _ in range(380):
            t = (lo+hi)/2
            h = (j*pi-t)/(2*k)
            if mp.sin(t)*mp.cos(h) < z*mp.cos(t)*mp.sin(h):
                lo = t
            else:
                hi = t
        a = mp.sin(h)**2
        v = (-1)**j * mp.sqrt(1+z*z*a/(1-a))
        assert abs(1-(mp.cos(2*k*h)-z*mp.tan(h)*mp.sin(2*k*h))/v)<mp.mpf("1e-68")
        y.append((2*mp.floor((a/s-1)/2)+1)*s)
        assert y[-1]<=a and a-y[-1]<2*s
        P.append(v)
    assert s<y[0] and y[-1]<1 and all(x<t for x,t in zip(y,y[1:]))
    L = [s/x*mp.fprod((s-t)/(x-t) for t in y if x!=t) for x in y]
    Q = mp.fprod(1-s/t for t in y) + mp.fdot(L,P)
    assert 0<Q<1
    w = mp.mpf('.5')/(1-Q*mp.fsum(a/b for a,b in zip(L,P)))
    q = [mp.mpf('.5'),w]+[-w*Q*a/b for a,b in zip(L,P)]
    assert min(q)>0 and abs(1-mp.fsum(q))<mp.mpf('1e-95')
    X, v = [0,s]+y, [1,Q]+P
    for t in range(1,k+1):
        assert abs(mp.fsum(a*b*c**t for a,b,c in zip(q,v,X)))<mp.mpf('1e-85')
    loss = 1-mp.fsum(a*b*b for a,b in zip(q,v))
    expense = mp.fsum(a*b/(1-b) for a,b in zip(q,X))
    assert 0<loss<delta and 0<expense<eps
    assert loss<pi*(4*k*k+2*k*z)/(2*(B-16*pi*k*k))
    assert expense<pi*(1+2*k/z)/(2*(B-16*pi*k*k))
    assert 2*pi*k*k/loss+pi/(2*expense)<=B+80*k*k
    return min(q), z/k


def main():
    checked = [trial(k,mp.mpf(delta),mp.mpf(eps))
               for k in [1,3,12]
               for delta in [".93",".5",".01","1e-22"]
               for eps in ["1e-32","1e-9","1","1e14"]]
    q,ratios = zip(*checked)
    print(f"{len(q)} extreme cases, smallest mass {mp.nstr(min(q),8)}")
    print("z/k range",mp.nstr(min(ratios),8),mp.nstr(max(ratios),8))


if __name__=="__main__":
    main()
