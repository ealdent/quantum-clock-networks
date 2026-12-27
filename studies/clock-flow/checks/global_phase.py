"""Compare uniform use with coherent routing across sectors of a total constraint."""
import numpy as np


def adj(a):
    return a.conj().T


def close(a, b):
    np.testing.assert_allclose(a, b, atol=1e-10, rtol=1e-10)


def run():
    levels = np.arange(3)
    h = (levels[:, None]-levels).ravel()
    rng = np.random.default_rng(41)
    eye = np.eye(9)
    q = np.diag((h == 0).astype(float))
    def commuting():
        return (h[:, None] == h)*(rng.normal(size=(9, 9))+1j*rng.normal(size=(9, 9)))
    a, b, c = (commuting() for _ in range(3))
    w = commuting()
    r = w @ adj(w)
    r /= np.trace(r)
    s = q @ r @ q
    s /= np.trace(s)
    checked = 0
    for t in np.linspace(0, 2*np.pi, 63):
        x = np.diag(np.exp(1j*t*h))
        # Degree two, including interference between distinct paths.
        def fixed(u):
            return a @ u @ b @ u @ c+c @ u @ b @ u @ a
        def routed(u):
            return eye+u @ c+fixed(u)
        close(fixed(x) @ r @ adj(fixed(x)), fixed(eye) @ r @ adj(fixed(eye)))
        close(routed(x) @ s @ adj(routed(x)), routed(eye) @ s @ adj(routed(eye)))
        click = (eye-x)/2
        close(np.trace(click @ s @ adj(click)), 0.)
        close(np.trace(click @ r @ adj(click)), np.sin(t*h/2)**2 @ np.diag(r))
        if 0 < t < 2*np.pi:
            assert np.trace(click @ r @ adj(click)).real > 1e-6
        checked += 1
    print(f"{checked} phases: fixed count invisible, coherent bypass invisible on zero support")


if __name__ == "__main__":
    run()
