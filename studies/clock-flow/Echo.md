# How soon can a redesigned probe distinguish two orders?

[Study 26](README.md) · [Periodic models](Return.md) · [Numerical checks](checks/echo.py)

Here the input can depend on the model. Its mean energy under $H_c$ is at most a fixed $E$. Supply one use of each translation, with identical settings $a=b=t$, in one of the two orders with equal priors. Choose the input in advance, allow an arbitrary stationary reference and allow any measurement of the result and reference. This task tests commutation. It does not optimize all conceivable experiments comparing two universes.

Write $D_s=e^{isL}$, so $L=-ip\partial_p$ on the one-particle space. In this note $D_s$ denotes a dilation, not an energy excess. Set $t=\tau c^{-1/4}$, $s=2\tau^2$ and
$$
C(x)=2\sqrt{d+x^2},\qquad
R(s)=\max_{x\ge0}\frac{1-\cos(sx)}{C(x)}.
$$
For fixed $\tau>0$ the optimal probability of a correct answer tends to
$$
\boxed{\quad \frac{1+\sqrt{1-\max(0,1-E R(s))^2}}{2}.\quad} \tag{2}
$$
At any $t=o(c^{-1/4})$ it tends to $1/2$. Thus any fixed positive budget can give a nonvanishing advantage on the scale $\sqrt{T_c}$ in this experiment, even though **every fixed input** still gives chance there. At this scale the limit permits perfect discrimination exactly for $E\ge1/R(s)$. The vacuum option matters.

## Charging for dilation

The proof reduces estimation to a bound on a single spectral measure. For two unitary outputs from a pure input $\psi$ with overlap $m$, the difference of the two state projections has eigenvalues $\pm\sqrt{1-|m|^2}$ on their span in the nondegenerate case, by its trace and squared trace. Projecting onto the positive part is optimal by diagonalization. Thus the success probability is $(1+\sqrt{1-|m|^2})/2$, with the same result at degeneracy. Purification suffices for mixed inputs with a reference. The overlap is $m=\langle\psi,G^* F\psi\rangle$. For context see [Becker et al. on energy-constrained discrimination](https://arxiv.org/abs/2006.06659).

On one particle the identity
$$
H_c^2-(P-Q_c)^2=2(PQ_c+Q_cP)=4(cL^2+d)
$$
holds on the smooth core of [Return](Return.md). In particular $\|H_c f\|^2\ge 4c\|Lf\|^2+4d\|f\|^2$ there, hence on the domain of $H_c$ by closure. Square-root monotonicity in quadratic form order gives $H_c\ge C(\sqrt c L)$. For clarity, form order reverses for the positive resolvents by the supremum formula for $\langle v,(A+\lambda)^{-1}v\rangle$ over $2\operatorname{Re}\langle v,f\rangle-\langle f,(A+\lambda)f\rangle$. Integrate $A(A+\lambda)^{-1}=1-\lambda(A+\lambda)^{-1}$ against $\lambda^{-1/2}d\lambda/\pi$ to obtain the square-root assertion.

On a sector of $j\ge1$ particles sum the inequalities and use the joint spectral theorem for the distinct $L_i$. The triangle inequality on the pairs $(\sqrt d,x_i)$ gives
$\sum C(x_i)\ge 2\sqrt{j^2d+(\sum x_i)^2}\ge C(\sum x_i)$. This bound is stable under a reference, arbitrary particle number and symmetrization. The vacuum costs zero. Denote the spectral measure of $\sqrt c L$ restricted to the excited part of the input by $\mu$, a subprobability. Then
$$\int C(x)d\mu(x)\le E .$$

## Upper bound on distinguishability

In (1) of [Return](Return.md), set $r=ct^2$, $k=1+r+r^2$, $s_c=2\log(k)/\sqrt c$. Both outer shifts have size $ct^3/k$. For a nonnegative generator $A$, the spectral inequality $|e^{iu}-1|^2\le 2|u|$ gives $\|(e^{ivA}-1)\psi\|\le\sqrt{2|v|\langle A\rangle}$. Remove one shift on the bra and one on the ket, so **both costs are on the input**. This yields the uniform estimate
$$
\left|m-\left(1-\mu(\mathbb R)+\int e^{is_c x}\,d\mu\right)\right|
\le 2\sqrt{2 E c t^3/k}.
$$
It follows that $1-\operatorname{Re}m\le ER(s_c)+2\sqrt{2 E c t^3/k}$. The price $R$ is $1/2$-Lipschitz because $|x|/C(x)\le1/2$. At the proposed scale $s_c\to s$ and the shift error goes to zero. At shorter scales both contributions vanish. This proves the upper bounds.

## Achieving the bound

The maximum for $s>0$ occurs with $\pi/2\le sx\le\pi$. Beyond $\pi$ one can use the point $\pi$ with smaller cost and maximal numerator. Below $\pi/2$, concavity of cosine gives $1-\cos z\le 2z/\pi$, while $C(z/s)\ge (2z/\pi) C(\pi/(2s))$. On the remaining compact interval the maximum exists. If desired, its unique point $z=sx$ solves
$$
z\cot(z/2)=\frac{z^2}{s^2d+z^2}.
$$
The left side decreases since $\sin z<z$, and the right increases. The signs at the two ends are opposite.

At this $x$ put $w=\min(E/C(x),1/(1-\cos(sx)))$. The distribution with mass $w/2$ at each of $\pm x$ and the remaining weight on the vacuum has real overlap $\max(0,1-E R(s))$. To show this limiting distribution is physically achievable, take $p_0=\sqrt{d+x^2}$ and normalized one-particle packets
$$
f_{\pm}(p)=N p^n \exp[-(n\mp i x/\sqrt c)p/p_0].
$$
Their $p$ laws are gamma distributions of shape $2n$ and mean $p_0$, with variance $p_0^2/(2n)$. Acting with $\sqrt c L$ gives the multiplier
$\pm x p/p_0 -i\sqrt c\,n (1-p/p_0)$. Thus the squared deviation about $\pm x$ is $(x^2+cn^2)/(2n)\to0$. Direct differentiation gives mean energy
$$
p_0+\frac{cn^2+x^2}{p_0}=C(x)+cn/p_0 .
$$
Use three orthogonal reference labels and a coherent superposition with weights $1-w_c,w_c/2,w_c/2$, where $w_c$ is $w$ with the energy denominator replaced by the actual packet cost. This obeys the budget for every $n$. Its dilation overlap tends to the optimal one, and the finite shift estimate still applies. An incoherent lottery with a classical flag would generally lose the phase information relative to the vacuum. Equation (2) follows.

## Independent check

For a packet $p^n\exp[-(X-iY)p]$ the free radial propagation maps its complex width $z=X-iY$ to $z/(1+ibcz)$ with amplitude factor $(1+ibcz)^{-2n}$. Substitute in the free equation or integrate a Gaussian. $U(a)$ subtracts $ia$ from the width. Integrating the two outputs with the original normalization gives the exact overlap
$$
\left(\frac{2X}{2X+r^2X-i[r^2Y+ar+bcr(X^2+Y^2)+2rY]}\right)^{2n},
\qquad r=cab .
$$
[echo.py](checks/echo.py) evaluates both width transport and the expanded formula at high precision. It checks the opposite-phase packets and energy constraint at three scales and compares the finite answers to (2). This does not extrapolate a proof from samples.

[EchoPrice](formal/EchoPrice.lean) and [EchoBound](formal/EchoBound.lean) prove localization and existence of the scalar maximizer, reduction of the measure cost, and optimization by a vacuum component and two opposite points. [EchoMatrix](formal/EchoMatrix.lean) and [EchoOverlap](formal/EchoOverlap.lean) prove the algebraic identities used for the operators, packet costs, Gaussian denominator and overlap bound. The representation, form closures, spectral integration inputs, convergence and discrimination arguments include written steps.
