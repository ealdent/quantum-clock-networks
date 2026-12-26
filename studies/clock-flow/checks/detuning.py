"""A finite rival for exact continuum resolvent data without mode truncation.

Construct the Gram matrix and the compressed operator directly from the
continuum's closed response functions via divided differences. High
precision is useful because nearby resolvent vectors are almost parallel.
"""
from functools import lru_cache

import mpmath as mp

mp.mp.dps = 90
one = mp.mpf(1)


def close(x,y,tol='1e-50'):
    assert abs(x-y) < mp.mpf(tol)*(1+abs(y)), (x,y)


class Interval:
    def __init__(self,s,a):
        self.s = s
        self.gap = s*s
        b = (1-a)/(1+a*mp.sinh(s)**2)
        self.p = [a,b]
        self.rho = [p*(1-p)*s*mp.tanh(s) for p in (a,b)]

    def response(self,i,j,z):
        """Projected ground pieces, including the ground pole."""
        w = mp.sqrt(z+self.gap)
        if i == j:
            return (self.p[i]-self.rho[i]*mp.coth(w)/w)/z
        return self.p[0]*self.p[1]*self.s*mp.sinh(self.s)/(z*w*mp.sinh(w))

    @lru_cache(None)
    def divided(self,i,j,points):
        if not points:
            return self.p[i] if i == j else mp.mpf(0)
        if points[0] == points[-1]:
            n = len(points)-1
            return (-1)**n*mp.diff(lambda z: self.response(i,j,z),points[0],n)/mp.factorial(n)
        return (self.divided(i,j,points[:-1])-self.divided(i,j,points[1:]))/(points[-1]-points[0])

    def pair(self,x,y,extra=()):
        # w=ground, e=first excited. Also include both undressed endpoints.
        i,z = x
        j,u = y
        terms = tuple(sorted(z+u+extra))
        if j < i:
            return self.pair(y,x,extra)
        if i<0:
            energy = 0 if i == -2 else self.gap
            if j<0:
                coeff = int(i == j)
            elif i == -2:
                coeff = self.p[j]
            else:
                coeff = (-1)**(1-j)*mp.sqrt(self.rho[j])/self.s
            return coeff/mp.fprod(energy+t for t in terms)
        return self.divided(i,j,terms)

    def impostor(self,points):
        labels = [(-2,()),(-1,()),(0,()),(1,())]+[(i,(z,)) for z in points for i in (0,1)]
        tau = min(points)
        G = mp.matrix([[self.pair(x,y) for y in labels] for x in labels])
        M = mp.matrix([[self.pair(x,y,(tau,)) for y in labels] for x in labels])
        L = mp.cholesky(G)
        V = L.T
        K = L**-1 * M * (L.T**-1)
        H = K**-1 - tau*mp.eye(len(labels))
        close(mp.norm(H-H.T),0)
        close(mp.norm(H*V[:,0]),0)
        close(mp.norm(H*V[:,1]-self.gap*V[:,1]),0)
        spectrum = mp.eigsy((H+H.T)/2,eigvals_only=True)
        close(spectrum[0],0)
        close(spectrum[1],self.gap)
        assert spectrum[2]>self.gap
        for j in (0,1):
            v = V[:,j+2]
            P = v*v.T/self.p[j]
            close(mp.norm(P*P-P),0)
            close(mp.norm(P*V[:,0]-v),0)
        for col,(j,t) in enumerate(labels[4:],4):
            close(mp.norm((H+t[0]*mp.eye(H.rows))*V[:,col]-V[:,j+2]),0)
        return H,V[:,2:4]


def main():
    runs = 0
    for s,a in ((one/3,one/5),(one,one/2),(mp.mpf('2.7'),mp.mpf('.72'))):
        clock = Interval(s,a)
        for points in [(one,), (one/4,one*4,one*25), (one/4,one,one*4,one*25,one*81)]:
            H,W = clock.impostor(points)
            for z in points:
                R = W.T * ((H+z*mp.eye(H.rows))**-1) * W
                for i in (0,1):
                    for j in (0,1):
                        close(R[i,j],clock.response(i,j,z))
            z = one*100**2
            rare = clock.response(0,1,z)
            other = (W.T*((H+z*mp.eye(H.rows))**-1)*W)[0,1]
            assert abs(other/rare)>10**12
            runs += 1
    print(f"PASS {runs} finite rivals from continuum data, all four responses and the gap")
    print("PASS off-grid detuning separates each rival by a factor exceeding 10^12")


if __name__ == "__main__":
    main()
