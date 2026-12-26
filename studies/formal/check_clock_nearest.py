"""Compare the nearest stationary input with independently constructed noisy tables."""
import numpy as np

from check_clock_pairing import dm, pinch, same
from check_clock_questions import buttons, squared_gap
from check_clock_visibility import density


def verify(levels, rng, bell=False):
    a, b, c, d = map(np.asarray, levels)
    h, k, u, v = (np.add.outer(i, j).ravel() for i, j in ((a,b),(c,d),(a,c),(b,d)))
    nx, ny = len(u), len(v)
    size = nx*ny
    order = np.arange(size).reshape(*map(len,levels)).transpose(0,2,1,3).ravel()
    clock = np.repeat(h, len(k))[order]
    def arrange(x, y):
        return np.kron(x,y)[np.ix_(order,order)]
    data = buttons(u,v)
    rows, cols, matrix, _mask, _inverse = data
    def rates(s):
        values = (1+matrix@s.ravel())/2
        same(values.imag, 0)
        return values.real.reshape(len(rows),len(cols))
    if bell:
        x = y = dm(np.eye(2).ravel()/np.sqrt(2))
    else:
        x, y = density(len(h),rng), density(len(k),rng)
    r = arrange(x,y)
    t = arrange(pinch(x,h),pinch(y,k))
    f, g = rates(r), rates(t)
    # Also test a competitor that need not factor or conserve the meter energy.
    z = pinch(density(size,rng), clock)
    q = rates(z)
    same(squared_gap(data,r,z), squared_gap(data,r,t)+squared_gap(data,t,z))
    diff = f-g
    width = abs(diff).max()
    mid = (f+g)/2
    same(max(abs(mid-f).max(),abs(mid-g).max()),width/2)
    modes = set()
    for a1,(i,j) in enumerate(rows):
        for a2,(k,l) in enumerate(cols):
            ij, kl = rows.index((j,i)), cols.index((l,k))
            direct = clock[i*ny+k] == clock[j*ny+l]
            crossed = clock[i*ny+l] == clock[j*ny+k]
            modes.add((direct,crossed))
            def score(law):
                u, v = law[a1,a2], law[ij,kl]
                if direct:
                    return 0 if crossed else (u+v-1)/2
                return (u-v)/2 if crossed else u-.5
            same(score(f),diff[a1,a2])
            same(score(q),0)
            assert abs(score(f)) <= max(abs(f[a1,a2]-q[a1,a2]),abs(f[ij,kl]-q[ij,kl]))+1e-12
            if width > 1e-10 and abs(diff[a1,a2]) == width:
                noise = rng.uniform(-.499,.499,f.shape)*width
                assert abs(score(f+noise)) > width/2 > abs(score(q+noise))
    if bell:
        same(width, .25)
        same(squared_gap(data,r,t), 1/32)
        same(np.linalg.eigvalsh((r-t)*data[3]), [-.25] + [0]*14 + [.25])
    return modes


if __name__ == "__main__":
    rng = np.random.default_rng(231)
    cases = [
        [[0,1]]*4,
        [[0,1],[1,2],[0,0,1],[1,2]],
        [[0,1],[0,2],[1,0],[2,0]],
        [[0,0],[1,2],[0,0],[0,2]],
    ]
    modes = set()
    for levels in cases:
        for _ in range(8):
            modes.update(verify(levels, rng))
    assert len(modes) == 4
    verify(cases[0], rng, bell=True)
    print("32 mixed product inputs. Both distances minimized by separate energy deletion.")
    print("All four two-rate formulas, simultaneous reversal, midpoint and noise threshold passed.")
    print("Bell inputs. Largest change 1/4. Common-table error 1/8. Weighted square 1/32.")
