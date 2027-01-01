"""Subleading clock price and a direct dual comparison (Section 18).

Sine endpoint, angular spectral factor, and finite matrix computations
are independent. The bracket below controls the continuous optimization
in K on the quadrature grid. It does not bound floating-point roundoff
or the change on replacing the full circle by midpoint quadrature.
"""
from functools import lru_cache
from math import pi, sin, sqrt
import numpy as np

from angular_law import angles, price_matrix


class AngularGrid:
    def __init__(self, n):
        self.x = (np.arange(n)+.5)*(pi/n)
        self.lap = 4*np.sin(self.x/2)**2
        self.n = n

    def potential(self, y):
        if y == 1:
            return self.lap
        if y == 0:
            return self.x**2
        a = angles(self.x, (1-y)/y)
        return (self.x-a)**2/(1-y)+4*np.sin(a/2)**2/y

    def shift(self, y):
        h = self.potential(y)
        log_term = np.log(h/self.lap)/self.lap
        log_term[self.x < 1.e-3] = (1-y**3)/12
        return 1.-2*np.mean(log_term)

    def matrix(self, q, weight):
        # Fourier moments on the symmetric midpoint grid.
        k = np.arange(q)
        even = np.r_[weight, weight[::-1]]
        co = (np.fft.rfft(even)[:q]*np.exp(-.5j*pi*k/self.n)).real/(2*self.n)
        return co[np.abs(k[:, None]-k)]

    @lru_cache(None)
    def scaled_min(self, q, k):
        if k == 0.:
            return 0.
        g = self.potential(1/(1+k))*k/(2+2*k)
        return q*q*np.linalg.eigvalsh(self.matrix(q, g))[0]

    def probe(self, q, y):
        # A feasible single tag. Use positive and negative angles by
        # reflection. Its density has an exact q-term Fourier square.
        k = (1-y)/y
        a = angles(self.x, k)
        dx = 4*np.sin(a/2)**2
        dv = (self.x-a)**2
        _, vectors = np.linalg.eigh(self.matrix(q, .5*(dv+k*dx)))
        modes = np.exp(1j*np.outer(self.x, np.arange(q)))
        prob = abs(modes @ vectors[:, 0])**2/self.n
        assert abs(np.sum(prob)-1.) < 2.e-13
        beta = q*sqrt(prob @ dx)
        cost = q*sqrt(prob @ dv)
        assert abs(self.scaled_min(q, k)-.5*(cost**2+k*beta**2)) < 5.e-10
        return beta, cost

    def bracket(self, q, y):
        # The minimized potential eigenvalue is concave in K. Chords
        # bound its value from below. In the final ray use monotonicity.
        beta, cost = self.probe(q, y)
        anchor = (1-y)/y
        u = cost/anchor
        target = cost+beta*beta/(2*u)
        tol = .00025/q
        segments = [(anchor, np.inf), (0., anchor)]
        count = 0
        while segments:
            left, right = segments.pop()
            a = self.scaled_min(q, left)
            if np.isfinite(right):
                slope = (self.scaled_min(q, right)-a)/(right-left)
            else:
                slope = 0.
            intercept = a-left*slope
            assert intercept > -1.e-8
            point = min(right, max(left, sqrt(2*max(0., intercept))/u))
            lower = u*point/2+slope/u+(intercept/(point*u) if point else 0.)
            count += 1
            assert count < 600
            if lower < target-tol:
                split = (left+right)/2 if np.isfinite(right) else max(left*2, 1.)
                assert split-left > 1.e-10
                segments.extend([(left, split), (split, right)])
        return beta, cost-tol, cost


def coefficients():
    grid = AngularGrid(1 << 15)
    ys = (0., .125, .25, .375, .5, .625, .75, .875, 1.)
    shifts = [grid.shift(v) for v in ys]
    assert np.min(np.diff(shifts)) > 0.
    assert abs(shifts[0]-.7600371437) < 2.e-9
    assert abs(shifts[-1]-1.) < 1.e-14
    for y, limit in zip(ys, shifts):
        h = grid.potential(y)
        assert np.min(h-grid.lap) > -2.e-15
        assert np.max(h-grid.x**2) < 2.e-15
        empirical = []
        for q in (15, 32, 63, 128):
            matrix = grid.matrix(q, h)
            value = np.linalg.eigvalsh(matrix)[0]
            if y == 0.:
                assert abs(value-np.linalg.eigvalsh(price_matrix(q))[0]) < 1.e-9
            if y == 1.:
                assert abs(value-4*sin(pi/(2*(q+1)))**2) < 1.e-13
            empirical.append(pi/sqrt(value)-q)
        assert abs(empirical[-1]-limit) < .004
        print(f"speed share={y:.3f}  asymptotic shift={limit:.9f}  "
              f"matrix at 128={empirical[-1]:.8f}")


def joint_prices():
    grid = AngularGrid(4096)
    for y in (.25, .5, .75):
        for q in (12, 24, 48, 96):
            beta, low, high = grid.bracket(q, y)
            shift = grid.shift(beta/pi)
            estimate = q*(1-(high+beta)/pi)
            error = abs(shift-estimate)
            assert error < 2./q
            print(f"q={q:2}  scaled chord={beta:.8f}  "
                  f"scaled price/4 in [{low:.8f}, {high:.8f}]  "
                  f"shift={estimate:.7f}  predicted={shift:.7f}")
        fine = AngularGrid(8192)
        fine_b, fine_p = fine.probe(q, y)
        assert max(abs(beta-fine_b), abs(high-fine_p)) < 1.e-7


if __name__ == "__main__":
    coefficients()
    joint_prices()
