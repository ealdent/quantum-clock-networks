# An areal clock from two finite gravitational harmonics

**Question.** A sequence of observation events is marked by numbers $u$. The marks can be distorted by an unknown nonlinear clock. Can we recover the area of the symmetry orbits and its signed rate of change from the gravitational radiation alone, with no calibration date and unknown quantum state?

**In the polarized vacuum $T^3$ reduction, there is an exact local answer.** A pair of harmonics suffices under the measurement and independence conditions below. Only *real second moments of changes between events* are used. There is no need to resolve arbitrarily high spatial frequencies. The cost is accurate dependence on nearby event marks. A one-harmonic version needs more derivatives.

## 1. What is supplied and what is recovered

The spatial period is $2\pi$. Use the standard unit overall scale, the nonzero modes, and the residual translation constraint. Let $t=t(u)>0$ be the unknown orbit area density. For the main theorem take a $C^4$ chart with $v=t'(u)\ne0$. A negative $v$ is allowed. For a positive integer $k$ let

$$
 H_k(t)=\tfrac12\sum_{j=c,s}\left(p_{k,j}(t)^2/t+k^2t q_{k,j}(t)^2\right),
 \qquad q'=p/t,\qquad p'=-k^2tq .
$$

Here primes on the modes refer to area. These real sine and cosine modes are normalized in the orthonormal spatial frame. $H_k$ is this pair's contribution to $2\pi\,\partial_t\bar\gamma$, the change of the spatial mean of the remaining logarithmic metric coefficient. The sum over the pair is invariant under rotations induced by rigid translations. Taking the square of the mean logarithmic change differs from averaging the square of a local metric.

The data for each selected harmonic are the real numbers
$$
 D_k(u,w)=\left\|g_k\int_{t(u)}^{t(w)} H_k(z)\,dz\,\psi\right\|^2,       \tag{1}
$$
for nearby pairs of marks. Here $\psi$ is one fixed state for a panel, in the domain of the three quadratics, and $g_k\ne0$ is any unknown constant gain. Different panels can use different states. They must use the same underlying area function. Equal independent gains are unnecessary. Formula (1) uses an ordinary, finite, **uncentered** second moment. For a centered experiment use the variance of this change throughout. That version has an extra rank condition, discussed below. Constant normalizations such as $1/(2\pi)$ can be absorbed in $g_k$.

The intended coupling measures the contribution accumulated between physical events. The marks only select the endpoints. No measurement of $t(u)$ or of elapsed area is given to the decoder. Synthesizing (1) by programming a known area-dependent kernel into a device would be circular as an explanation of where a clock comes from. The result is an inverse theorem conditional on access to these statistics. A physical construction of the triggers and bulk coupling would be a further result. There is no assumption of a pre-existing calibrated lapse in the inverse calculation. The field equation, the areal branch, the spatial frequency scale and a way to select neighboring events remain inputs.

## 2. A procedure using only the data

For each harmonic calculate, at the same mark $u$,
$$
 G_{ij}=-\tfrac12\left.\partial_x^i\partial_y^j D_k(x,y)\right|_{x=y=u},
 \qquad 1\le i,j\le4 .
$$
Let $G_3$ be the upper $3\times3$ block. If $G_3$ is nonsingular, solve
$$
                G_3 (c_k,b_k,a_k)^{\mathsf T}
                  =(G_{14},G_{24},G_{34})^{\mathsf T}.                  \tag{2}
$$
These are Gram entries. If $F_k(u)$ is the integrated vector in (1) from an arbitrary origin to $u$, then $D_k(x,y)=\|F_k(x)-F_k(y)\|^2$. The cross derivatives are $\Re\langle F_k^{(i)},F_k^{(j)}\rangle$. Although $G_{44}$ has total derivative order eight, only four derivatives on each vector are needed. The pure one-variable terms cancel. One can instead take inner products of finite differences by using squared distances. This avoids derivatives of any unmeasured phase or choice of vector basis.

For two distinct frequencies $k,l$ use differences in the order $k-l$. Define
$$
 L=-\frac{b_k-b_l}{4(k^2-l^2)},\qquad
 n=-\frac{c_k-c_l}{b_k-b_l},\qquad
 r=3n-a_k/2 .
$$
The answers are
$$
 \boxed{\quad t=\sqrt L/|r|,\qquad dt/du=t r,\qquad t''/t'=n .\quad}       \tag{3}
$$
Here $L>0,\ a_k=a_l$ and $r\ne0$ are checks on admissible exact data. In particular one can compare the direction in which area changes with the ordering of the event marks. Reversing those marks reverses this sign. No thermodynamic arrow follows.

## 3. Proof from the reduced field equation

Rescale the **raw** canonical oscillator at each area by $X=\sqrt{kt}\,q$ and $W=p/\sqrt{kt}$. Then $X'=kW+X/(2t)$ and $W'=-kX-W/(2t)$. Use symmetrized products and sum both oscillators. Introduce three quadratics
$$
 H=\tfrac k2\sum(X^2+W^2),\quad B=\tfrac k2\sum(X^2-W^2),\quad
 U=\tfrac k2\sum(XW+WX).
$$
Differentiation gives $H'=B/t,\ B'=H/t+2kU,\ U'=-2kB$. Hence
$$
             H'''+(2/t)H''+(4k^2-1/t^2)H'+H/t^3=0.                      \tag{4}
$$
These identities hold for the exact solutions, including through any number of returns around the circle. They apply to any fixed real linear image of the quadratics, including the action on a vector, multiplication by the gain and centering against that vector. Use a common Heisenberg picture.

Write $Y=F'=g_k v H(t)\psi$. In this paragraph a dot is a derivative in the unknown mark. Set $n=\dot v/v,\ r=v/t,\ K=k^2v^2$. Chain differentiation of (4) yields
$$
 \dddot Y=a\ddot Y+b\dot Y+cY,\qquad
 \begin{aligned}
 a &=6n-2r,\\
 b &=4\dot n-11n^2+6rn+r^2-4K,\\
 c &=\ddot n-7n\dot n+6n^3+2r\dot n-4rn^2-nr^2-r^3+4Kn .
 \end{aligned}                                                          \tag{5}
$$
Thus (2) gives the true scalar coefficients whenever the first three vectors are real-linearly independent. Taking differences of (5) gives (3). In particular the unknown state drops out before comparing the two harmonics. This is exact at any positive area and every nonzero chart rate.

## 4. Why rank can be tested, and when it is guaranteed

The transformation from $(H,B,U)$ to the first three derivatives of $F$ is triangular, with nonzero diagonal $g_k(v,v^2/t,2kv^3/t)$. Pullback of the initial quadratic forms by canonical evolution is invertible. The rank issue is therefore exactly whether a real linear combination of $H,B,U$ kills the input vector (or is a scalar on it in the centered version).

For the ordinary second moment it suffices that the vector be nonzero on a common domain with the quadratic commutator identities valid as forms. Here is the argument for normalized vectors. Put $h=\langle H\rangle$, $b=\langle B\rangle$, $d=\langle U\rangle$. The oscillator uncertainty relation gives $h>0$ and $h^2>b^2+d^2$. For example, concatenate $X_j\psi$ and $W_j\psi$ into two vectors in a direct sum. The imaginary part of their inner product is one, so Cauchy–Schwarz gives $h^2-b^2-d^2\ge k^2$.

Suppose $A=\alpha H+\beta B+\eta U$ kills the vector. Then $\langle A\rangle=0$, and the expectation of its commutator with each of $H,B,U$ vanishes. The canonical relations give
$$
 [H,B]=-2ikU,\qquad [B,U]=2ikH,\qquad [U,H]=-2ikB .
$$
Consequently $\eta h=-\alpha d,\ \beta h=-\alpha b$. The zero mean now forces $\alpha(h^2-b^2-d^2)=0$, and all three coefficients vanish. This includes every finite oscillator Schwartz state, with the other modes allowed to be spectators. It also explains why the **zero-point contribution** of this finite oscillator matters. The proof does not transfer unchanged to an uncentered square after arbitrary scalar subtractions.

For the variance version, subtraction of scalar counterterms is harmless. Rank can drop, for example in the oscillator vacuum, an eigenvector of $H$ in its own scaled plane. The measured test (2) detects that loss. A superposition of a vacuum and a radial excitation with three pairs has full centered rank. The number part has two distinct eigenvalues and the raising and lowering parts shift the pair number by one into disjoint sectors. Both real off-diagonal coefficients must vanish and the number coefficient must vanish too. A second way to get full centered rank is to use a strictly positive mixture on the radial sector with finite fourth moments.

## 5. One harmonic with constant gain

If the mark is $C^6$, one harmonic with the same rank test suffices. Compute (2) as a function of the mark. The identities
$$
 \begin{aligned}
 r^3&=\frac9{32}\left(\ddot a-a\dot a+a^3/18-\dot b-2c\right),\\
 K&=\frac{2r^2}9-\frac b4-\frac{11a^2}{144}+\frac{\dot a}6
 \end{aligned}                                                          \tag{6}
$$
follow from (5), $\dot r=r(n-r)$ and $\dot K=2nK$. The real cube root fixes the sign. Use $t=\sqrt K/(k|r|)$ and $v=tr$. Equation (6) strengthens sufficiency. It makes no claim of an optimal derivative order.


## 6. Two harmonics with varying gain inside the integral

There is a useful extension when the integrand is measured with a nonzero varying gain. Assume smooth data and the same real rank test. The two gains may differ. In each harmonic the unknown scalar function multiplies $Y=F'$, **inside** the integral defining $F$. Multiplying the already integrated distance by a function of the endpoints is a different model.

For $Y'''=aY''+bY'+cY$ compute
$$
 P=a'-a^2/3-b,\qquad
 J=-a''/6+aa'/3-2a^3/27-ab/3+b'/2-c .
$$
To see the cancellation, set $Y=\exp(\int a/3)\,Z$. The normalized equation is $Z'''+P Z'+(J+P'/2)Z=0$. A multiplier $g$ on $Y$ changes $a$ to $a+3g'/g$. The normalized vector changes only by a constant, so $P,J$ are the same. This is the usual reduction of a linear differential equation. The projective invariant has classical precedents, see [Doubrov](https://arxiv.org/abs/math/0702251).

Substituting (5) and using $r'=r(n-r)$ and $K'=2nK$ gives
$$
 P_k=4K+2n'-n^2-r^2/3,\qquad
 J_k=16r^3/27-8Kr/3 .
$$
Consequently two frequencies recover $v^2=(P_k-P_l)/[4(k^2-l^2)]$ and $r=-3(J_k-J_l)/[2(P_k-P_l)]$. The same date and direction formulas apply. This is a written derivation for smooth curves. The relevant [Lean-checked gain cancellation for pulses](PULSE.md) uses a different second-order equation and a different measurement.

[Other gravitational clocks](README.md) · [Verification scope](VERIFICATION.md)
