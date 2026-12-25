"""Moment matching, dilaton exterior, relational brackets and full field jets."""
from fractions import Fraction as R

LEFT, RIGHT = (3, 3, 3, 7), (1, 5, 5, 5)
WIDTH = R(1, 256)


def data(centers, spread):
    return [(R(c, 8)+t, w/4) for c in centers for t, w in spread]


def jet(x, y, pulses):
    # N, Nx, Ny, Nxx, Nxy, Nyy. Sample away from the ideal shells.
    x, y = R(x), R(y)
    n = 1-x*y + R(7, 2)*x + R(5, 2)*y - x*x/2-x**3*y/6
    # b=7/2, c=5/2 include the massless observer sector Txx=1.
    nx, ny = -y+R(7, 2)-x-x*x*y/2, -x+R(5, 2)-x**3/6
    nxx, nxy, nyy = -1-x*y, -1-x*x/2, 0
    for s, w in pulses:
        assert x != s
        if x > s:
            n -= w*(x-s)*(1+s*y)
            nx -= w*(1+s*y)
            ny -= w*(x-s)*s
            nxy -= w*s
    d = 1+x*y
    assert nxx == -d and nyy == 0 and d*nxy-x*nx-y*ny+n == 0
    return n, nx, ny, nxx, nxy, nyy


def F(z, pulses):
    return jet(z, z, pulses)[0] - (1+z*z)*R(9, 4)


def main():
    count = exterior = 0
    for k in range(1, 10):
        spread = [(-WIDTH/k, R(1, 3)), (WIDTH/(2*k), R(2, 3))]
        left, right = data(LEFT, spread), data(RIGHT, spread)
        for j in range(3):
            assert sum(w*s**j for s, w in left) == sum(w*s**j for s, w in right)
        for i in range(18):
            x = R(i, 17)
            for t in range(12):
                y = R(t, 11)
                a, b = jet(x, y, left), jet(x, y, right)
                count += 2
                if x < R(1, 8)-WIDTH or x > R(7, 8)+WIDTH:
                    assert a == b
                    exterior += 1
        for p in left, right:
            assert jet(0, 0, p)[0] == 1
            assert jet(0, 1, p)[0] == jet(1, 0, p)[0] == R(7, 2)
            assert F(R(0), p) < 0 < F(R(1), p)
            assert F(R(1, 2), p) > 0
        assert F(R(127, 512), left) > 0 > F(R(129, 512), right)
        for pulses, sign in [(left, -1), (right, 1)]:
            low, high = R(0), R(1, 2)
            for _ in range(32):
                z = (low+high)/2
                if F(z, pulses) < 0:
                    low = z
                else:
                    high = z
            for z in low, high:
                assert all(sign*(z-R(1, 4)+m) > 0 for m in (-R(1, 512), R(1, 512)))
    assert (R(4, 5)+R(1, 2))/2 == R(13, 20)
    print(f"{count} JT equations away from null shells, {exterior} identical exterior jets, "
          "9 matched source pairs and both readout brackets passed.")


if __name__ == "__main__":
    main()
