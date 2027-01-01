# When clock readings approach Schrödinger evolution

[Study 26](README.md) · [Finite law](Resonance.md) · [Energy obstruction](Scale.md) · [Independent tests](checks/refinement.py)

Suppose an unordered set of contacts has passed the tests for a circle. The order leaves a second question. How far apart are two readings? There is a candidate entirely in the bare clock data. **The duration of a set of consecutive contacts is $2b$ times its bare probability.** A pair of scalar responses and their slopes can certify when this coordinate works for arbitrary quantum systems, including the raw states at the clock positions.

The theorem compares solutions of stationary constraints with a specified law of quantum evolution. It supplies neither an origin nor the fact of passage. It even gives clocks with arbitrarily accurate scalar phases and badly misleading physical readings.

## 1. Tests with no time variable

Use the $N$ positions, weights $p_i$, scale $b>0$, and offsets $t_i=d_i/b$ from [Scale](Scale.md), reference included. A physical Hermitian addition $V_i$ is in a prescribed energy band $\|bV_i\|\le r$, where $r>0$ is fixed. Write
$$
bV_i=rF_i,\qquad z_i=r p_i,\qquad h_i=t_i z_i,\qquad s_i=h_i^2+z_i^2 .
$$
The $F_i$ are arbitrary Hermitian contractions. They can all be different, they need not commute, and the payload dimension can grow with $N$. The matrices are simultaneous diagonal blocks in the stationary equation. They have no externally supplied time dependence.

For the two scalar tests all sites receive the same physical energy $x/b$ with $x=\pm r$. Let $\Theta(x)$ be the accumulated half phase, continued from zero. Equivalently compute it from the independently calibrated contacts. Put
$$
d_i^\pm=(1\pm h_i)^2+z_i^2,\qquad
M=\sum_i p_i z_i^2,\qquad
E=\Theta'(r)+\Theta'(-r)-\sum_i\frac{2p_i}{1+z_i^2}.
$$

Check two conditions:
$$
\Theta(r)-\Theta(-r)\le\pi/2,\qquad 2\max_i z_i\le1 .\tag{1}
$$
The first is sufficient. If every $s_i\le1$ is available from calibration, that local condition can replace it. Use **unwrapped** phases and derivatives with respect to $x$. Existence of a zero eigenvalue alone does not measure them. These quantities can be predicted from the inverse experiment even when the uniform test energies do not return a stationary state. For independent experimental verification one would need phase-sensitive compensation or equivalent measurements with calibrated branches.

**Diagnostic.** $E\ge0$. Equality means *all* offsets vanish. Along refinements with $\max p_i\to0$, the following statements are equivalent under (1).

* $E\to0$.
* The worst root-mean-square discrepancy between the raw states and the corresponding incoming boundary vectors goes to zero, for arbitrary allowed independent contacts and unit cut inputs, before imposing the final return.

When these hold, **every partial product of gates in the inferred order converges in operator norm** to the corresponding product of standard spectral exponentials
$$
U_i^{\rm ideal}=\exp(2i z_i F_i)=\exp(2i b p_i V_i).
$$
Every actual closing state satisfies the same estimates, including its physical displays. The sign is fixed by the orientation and the sign of the additive term. To use the convention $e^{-iH_{\rm sys}\tau}$ with $\hbar=1$, set $V_i=-H_{\rm sys}$. For a fixed generator the product is its ordinary evolution at $\tau=2b\sum_{j<i}p_j$ at the incoming face of position $i$. The mesh goes to zero, and the full inferred circle has duration $2b$.

[Limit.lean](formal/Limit.lean) proves the equivalence for the squared discrepancy below and the convergence of all products, allowing the positions, operators and dimensions to vary. [Trajectory.lean](formal/Trajectory.lean) gives the weighted raw history bound and proves the fixed-generator addition law. The argument for a continuous field of generators at the end uses an additional regularity hypothesis.

## 2. Why both slopes matter

The single-site half phase is the argument of $1+x p_i(t_i+i)$. At positive $x$ this is $\alpha(t_i+1/(p_i x))$ with $\alpha=\operatorname{arccot}\in(0,\pi)$. At negative $x$ subtract $\pi$ for the continuous branch near zero. Its derivative at either test is $p_i/d_i^\pm$. That is exactly the squared raw amplitude weight for a unit incoming scalar. In (1) each site's contribution is
$$
\alpha((1+h_i)/z_i)+\alpha((1-h_i)/z_i).
$$
It belongs to $(0,\pi)$, and its cosine has the sign of $1-s_i$. This proves the local guard. [Slope.lean](formal/Slope.lean) verifies the derivative away from zero and the guard.

Drop indices temporarily. The key algebra is
$$
e=\frac1{d^+}+\frac1{d^-}-\frac{2}{1+z^2}
=\frac{2h^2(3-s)}{(1+z^2)d^+d^-}.
$$
In particular $E=\sum p_i e_i$ detects offsets of opposite signs that cancel in the first derivative of the rate. Put
$$
a_i^2=\frac{s_i}{(1-|h_i|)^2+z_i^2},\qquad D=\sum_i p_i a_i^2,\qquad C=3E+2M .
$$
One has $e_i\le6a_i^2$ and $a_i^2\le(1+2z_i^2)e_i+2z_i^2$. To see the second inequality, write $S=1/d^++1/d^-$. Then $a^2\le sS$ and $h^2S\le(1+z^2)e$ since $1+s\le3-s$. For the first inequality the larger denominator is at least one. Consequently
$$
0\le E\le6D,\qquad D\le C,\qquad 0<M\le r^2(\max p_i)^2 .
$$
[Occupation.lean](formal/Occupation.lean) and [Certificate.lean](formal/Certificate.lean) verify these scalar and aggregate bounds on the signal and discrepancy. The mesh estimate follows by summation.

## 3. Arbitrary quantum contacts

The incoming and outgoing values at one site, in terms of the **raw aligned amplitude** $X$, are
$$
u=X+(h-iz)FX,\qquad Uu=X+(h+iz)FX.
$$
They are the two faces from [the finite law](Resonance.md). The first map is invertible. For a Hermitian contraction $F$ and $|h|\le1$,
$$
\begin{aligned}
\|u\|^2
 &= \|X\|^2+2h\Re\langle X,FX\rangle+s\|FX\|^2\\
 &\ge (1-|h|)\|X\|^2+(s-|h|)\|FX\|^2\\
 &\ge ((1-|h|)^2+z^2)\|FX\|^2 .
\end{aligned}
$$
Hence $\|X-u\|^2=s\|FX\|^2\le a^2\|u\|^2$. Equality is possible on every site simultaneously before imposing closure by choosing the scalar endpoint that minimizes its denominator. Incoming vectors all have the same norm. Thus $D$ really is the worst squared discrepancy with unit input. The independent choices need not close a loop. [Display.lean](formal/Display.lean) proves the bound without diagonalization.

Subtracting the faces gives $Uu-u=2iz FX$. Therefore
$$
\|U-\exp(2izF)\|\le 2z a+(2z)^2 .
$$
The last term uses the spectral theorem for $F$ and $|e^w-1-w|\le |w|^2$ for $|w|\le1$. [Schrodinger.lean](formal/Schrodinger.lean) defines this independent exponential in an orthonormal eigenbasis and proves the group, norm and approximation statements. [Evolution.lean](formal/Evolution.lean) proves the single-step and product estimates.

Errors add along any list of distinct positions because the gates are unitary. By weighted Cauchy-Schwarz, $\sum p_i a_i\le\sqrt C$ and $\sum p_i z_i\le\sqrt M$. A uniform bound on every partial product is
$$
B=2r\sqrt C+4r\sqrt M .
$$
Write $Y_i$ for the ideal incoming vector obtained from the preceding sites. The complete raw history obeys
$$
\sum_i p_i\|X_i-Y_i\|^2\le 2(C+B^2)\|u_{\rm cut}\|^2 . \tag{2}
$$
Here the **actual physical amplitudes** include $\psi_i$, whose squared magnitude is $p_i$. If the cut input is unit and the right side is $\epsilon^2<1$, the norm of the full raw vector differs from one by at most $\epsilon$. Normalizing changes the vector by at most another $\epsilon$. This controls joint observations, including ones that see the clock. It need not uniformly control a conditional distribution at an arbitrarily rare reading.

## 4. Existence and the price of closure

A near return does not imply an exactly stationary history. For an explicit sequence with exact closure take $N=2n+1$ equally weighted positions, zero offsets and a passive reference. Put any Hermitian contractions on the next $n$ sites. On the remaining $n$ sites use their negatives in reverse order. The gates invert in pairs. Every input is allowed, including arbitrary entanglement. Here $E=0$, $M=r^2/N^2$, and (1) holds for $r\le1/2$. The first half can approximate an arbitrary bounded history over an interval. The second half reverses it. The whole construction is reversible and picks no blank state by itself.

If a particular continuous $V(\tau)$ is to be recovered, require the matrices on finer cells to sample that field, with $\|bV\|\le r$. The product is the exact propagator for the corresponding piecewise constant field. The norm difference from the continuous propagator is bounded by the integral of the norm difference of the two fields. Differentiate their relative product and use unitarity. On a compact interval uniform continuity makes this additional error vanish. That argument assumes the field's continuity in the reconstructed coordinate. The all-products estimate itself requires no such assumption.

## 5. Why accurate phases alone fail

Take odd $N$, uniform $p=1/N$ and $r=0.4$. At two nonreference positions set $h_i=\pm(1-N^{-3/4})$. Put all other offsets at zero. The bare grounded inverse is nonsingular by the spectrum formula in [Scale](Scale.md), since the two opposite angles sum to $\pi$ and the total is $N\pi/2$. The endpoint half phases converge to $\pm r$. The exceptional contribution is of order $N^{-1/4}$.

Now give the two exceptional positions opposite scalar loads, choosing the sign that makes both real denominators small. Leave every other position passive. The two gates cancel exactly. At each exceptional site the intensity in the aligned frame is
$$
\rho_N=(N^{-3/2}+r^2/N^2)^{-1}.
$$
Those two readings take probability $2\rho_N/(N-2+2\rho_N)\to1$, although their bare mass tends to zero. The slopes detect the concentration. [The independent check](checks/refinement.py) solves the physical matrices for the smaller sizes and evaluates the exact expression up through $N=16{,}385$. It also checks 36 closing histories with noncommuting operators and six fixed-generator refinements.

The recovered time here is a coordinate with a composition law and a rate shared by the specified class of probes. Independent evidence for an arrow, for a preparation, or for the claim that a measurement makes the evolution occur would have to do more.
