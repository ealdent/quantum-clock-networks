# The cost of perfect dates between the two limits

[Study 26](README.md) · [The optimum](TickOptimum.md) · [Clock units](TimePOVM.md)

How far is the best continuously readable, perfectly sampled clock from the two simpler approximations? Use the notation and equations of [TickOptimum](TickOptimum.md), with $V=V_{\min}(D)$ and $L=D+1/2$. The proposed endpoint formulas are
$$
\begin{aligned}
D\downarrow0:\quad V&=\frac1D-\frac{4}{(1+1/\sqrt2)^2D}\,e^{-2/D}(1+o(1)),\\
L\to\infty:\quad V&=\frac{K}{L^2}+\frac{K^2}{180L^6}+O(L^{-7}),\qquad K=4a^3/27,
\end{aligned}
$$
where $a$ is the first positive zero of $\operatorname{Ai}(-a)$. The second term at high energy isolates the price of exact ticks over the unrestricted continuous optimum. Both are written arguments. The small-excess correction is exponentially small, and subtracting two approximate costs is a poor numerical test of it.

## Near the minimum energy for ticks

Let $s=\sqrt\alpha$ tend to infinity. In the scaled coordinate $J(s)=\int_0^s(A+B)dz$. The [two-band trial](TimePOVM.md) with width $1/s$ has $J\to2$. By (5), $J$ is increasing, so $J\le2$. Thus $D\le 2/s$ and $0<b<D$. The fold gives $1-u_0(s)^2\le b$, whence $u_0(s)\to1$. The square completion
$$
J-2u_0(s)=\int_0^s\left[
\|u'-(e_0-u_0u)\|^2+\sum_{n\ge2}(n-1)u_n^2
\right]dz \tag{6}
$$
now implies $J\to2$ and convergence of the integral to zero. Here $e_i$ is the $i$th coordinate vector. At the left endpoint $u(0)\to e_1$. On any fixed compact interval the first term of (6) gives uniform convergence to
$$u_0=\tanh z,\qquad u_1=\operatorname{sech}z,\qquad u_n=0\quad(n\ge2).$$
Indeed integrate the error in the first-order equation, use Cauchy–Schwarz on that interval and the Lipschitz bound of the field on the unit ball, then Gronwall. Also $\int_0^s A-\int_0^s B\to0$ since $\|e_0-u_0 u\|^2=1-u_0^2\le B$ and (6) controls the difference with both terms. Therefore $sb\to0$ and $\int_0^s B\to1$.

Put $W_s=A+B=2B-b/2$, extended by zero beyond the first cell for this limit. Then $W_s\to2\operatorname{sech}^2 z$ in $L^1$ on the positive ray. Indeed on compact intervals the contribution of $n\ge2$ in $B$ is bounded in integral by twice the weighted error in (6). The total masses converge to 2. Monotonicity of $B$ also bounds the supremum after a large fixed $Z$ by an arbitrarily small constant. Equation (4) then gives local convergence of each first derivative by integration and convergence of the functions.

### The next band sets the boundary condition

For $z\ge0$ define $y(z)=f(2+z/s)/f(2)$ without truncating the next cells. It tends to zero at infinity, $y(0)=1$, and
$$
y''=\big(2+\lfloor z/s\rfloor-W_s(z\bmod s)\big)y.
$$
The coefficient is at least $-3b/2$ because $W_s(0)=2+3b/2$. It is bounded below by a fixed positive constant after a fixed $Z$ for all sufficiently large $s$, including every later cell. Thus $y$ is decreasing after $Z$. Its maximum is at most 2 for large $s$. If attained at an interior point before $Z$, integrate $y''\ge-(3b/2)\max y$ back to zero from that point of zero derivative to get $\max y\le 1+(3bZ^2/4)\max y$. Exponential comparison after $Z$ now gives $y(z)\le C e^{-\kappa z}$ with uniform positive constants. For this comparison subtract the matching decaying exponential and use that a positive interior maximum is impossible for the difference, which vanishes at both ends. On a positive interval its derivative is locally absolutely continuous and its second derivative is nonnegative almost everywhere. Convexity therefore holds even across a seam.

The normalized decaying solution of the limiting equation is
$$
g(z)=(1+\tanh z/\sqrt2)e^{-\sqrt2 z},\qquad
g''=(2-2\operatorname{sech}^2 z)g.
$$
Integrate $(y'g-yg')'$ on the half-line. Its integral goes to zero since the coefficients converge locally in $L^1$, $y$ is uniformly bounded and the tail is dominated by a constant times $(1+z)g(z)$. The boundary term at infinity vanishes by the decay estimates. Hence
$$
\frac{u_1'(s)}{u_1(s)}=y'(0)\ \longrightarrow\ g'(0)=-1/\sqrt2 .
$$
Also $u_2(s)/u_1(s)=y(s)\le C e^{-\kappa s}$. For $n\ge3$ the corresponding equation from $f(n+z/s)$ has a uniformly positive coefficient on the whole ray. Exponential comparison gives $u_n(s)\le e^{-\kappa s}u_{n-1}(s)$ after decreasing $\kappa$ if needed. Thus $b\sim u_1(s)^2$.

### The first band sets the prefactor

On $[Z,s]$ with $Z$ large, $u_1''=(1-W_s)u_1\ge0$ and the endpoint derivative is negative. Therefore
$$
R(z)=e^z(u_1-u_1')/2,\qquad 0\le R'=e^z W_s u_1/2\le W_s R .
$$
At fixed $Z$, $R(Z)$ converges to the corresponding value for $\operatorname{sech}z$, which tends to 2 as $Z\to\infty$. The integral tail of $W_s$ vanishes in the same two limits, so $R(s)\to2$. Combining the endpoint value and slope gives
$$b\sim C e^{-2s},\qquad C=\frac{16}{(1+1/\sqrt2)^2} .$$
Here $C$ is the exact limiting coefficient. Integrate $J'=b/2$ from $s$ to infinity to get $J=2-(C/4)e^{-2s}(1+o(1))$. Since $D=J/(2s)+b/4$, $1/D=s+O(s^2 e^{-2s})$. Finally $V=sJ-s^2D=1/D-D(s-1/D)^2+s(J-2)$. The squared term is of smaller order, proving the first expansion.

## At high energy

Use $\varepsilon=\alpha^{1/3}$ and the normalized positive Dirichlet Airy ground state $h$ from [TimePOVM](TimePOVM.md). Its squared slope at zero is 1, by integrating $[h'^2-(x-a)h^2]'=-h^2$. Write $f(\lambda)=\sqrt\varepsilon h(\varepsilon\lambda)$ for the *unconstrained* optimizer and $S=S_f$. With $B_2(x)=x^2-x+1/6$ and $B_3(x)=x^3-3x^2/2+x/2$, uniformly on the unit interval,
$$
S=1-\varepsilon^3 B_3/3+O(\varepsilon^4),\qquad
S'=-\varepsilon^3 B_2+O(\varepsilon^4).
$$
Indeed apply the shifted Euler–Maclaurin formula to $w=h^2$ and **separately** to $w'$. The $j$th endpoint term for $\varepsilon\sum_{n\ge0}w(\varepsilon(n+x))$ is $-\varepsilon^j B_j(x)w^{(j-1)}(0)/j!$. Here $w(0)=w'(0)=0$, $w''(0)=2$. The remainder after order $k$ is bounded by $\varepsilon^k\|B_k\|_\infty \|w^{(k)}\|_1/k!$ from repeated integration by parts against periodic Bernoulli polynomials. Use $k=4$ for $w$, $k=3$ for $w'$ with one additional $\varepsilon$. The derivatives are integrable by the Airy equation and decay.

Put $F=f'/f$. For a normalized profile $g$ the unconstrained excess is
$$
J_g=\int(g'-Fg)^2=\int (g'^2+\alpha\lambda g^2)-a\varepsilon^2 .
$$
The same approximation argument as in (3) applies. For the admissible trial $f/\sqrt S$ it gives
$$
J_{f/\sqrt S}=\tfrac14\int_0^1 S'^2/S^2
=\varepsilon^6/720+O(\varepsilon^7)
$$
because $\int_0^1 B_2^2=1/180$.

**Why reweighting loses no leading precision.** Take the true nonnegative constrained minimizer $g$ and write $e=g-f$. The unconstrained Airy gap is a fixed positive constant times $\varepsilon^2$, by dilation, compactness of the form embedding and the simple ground state. Since $\langle f,g\rangle\ge0$ the upper bound gives $\|e\|_2=O(\varepsilon^2)$. The shifted quadratic form of $e$ is $J_g$ since $f$ is the ground state. Thus $\|e'\|_2=O(\varepsilon^3)$ and $\|Fe\|_2=O(\varepsilon^3)$ by subtracting the first-order residual.

Extend $B_2$ periodically. We have
$$
\int F f^2 B_2 =\tfrac12\int_0^1 S' B_2=-\varepsilon^3/360+O(\varepsilon^4).
$$
Changing $f^2$ to $g^2$ costs $O(\varepsilon^4)$. In fact $\int |Fe^2|=O(\varepsilon^5)$, and the cross term uses $\int f'e B_2$. Integrate by parts against the bounded periodic primitive $B_3/3$ to bound this by a constant times $\|f''\|_2\|e\|_2+\|f'\|_2\|e'\|_2=O(\varepsilon^4)$. There is no seam term. Now the exact fold forces $\int gg' B_2=0$ and $\int g^2 B_2^2=1/180$. Cauchy–Schwarz on $(g'-Fg)$ against $g B_2$ gives $J_g\ge\varepsilon^6/720-O(\varepsilon^7)$, as required.

Consequently $P(\alpha)=a\alpha^{2/3}+\alpha^2/720+O(\alpha^{7/3})$. In maximizing $P(\alpha)-L\alpha$ set $y=L\alpha^{1/3}$. The maximizing $\alpha$ tends to zero. The objective is positive there, so $y$ stays bounded by the leading expansion. Multiply by $L^2$ to get $ay^2-y^3+y^6/(720L^4)+O(L^{-5})$. Its leading part has unique maximum $K$ at $y_0=2a/3$. On a bounded positive interval the loss from $y_0$ is at least a constant times $(y-y_0)^2$, by exact factorization. Variation of the correction is at most $O(L^{-4})|y-y_0|$, so optimizing that variation gains at most $O(L^{-8})$. Since $y_0^3=2K$, dividing back by $L^2$ gives the second expansion.
