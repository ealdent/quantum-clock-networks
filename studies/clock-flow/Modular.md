# How large can the calibrated one-way response be?

[Study 26](README.md) · [State fluctuations](Arrow.md) · [Spectator calibration](Calibration.md) · [Approximate silence](Outer.md) · [Full operator test](CausalLine.md)

The algebraic filter in [Arrow](Arrow.md) gave a sharp $1/2$. It failed the independent-spectator test. We can solve the same question for the logarithmic rate selected by that test. The answer now depends on the chosen frequency unit. Nothing in the response alone selects a second on a laboratory watch.

## Raw direction and a sharp bound

On the complexification of the real fluctuation space let $D=iR$, $L=2\operatorname{atanh}D$ as in [Calibration](Calibration.md). For any orthogonal filter $U$ commuting with $R$, set $s_n=c(b,U^n a)$. We always have
$$
s_n=\langle -URb,U^{n+1}a\rangle .
$$
Thus $s_n=0$ for $n\ge0$ and $s_{-1}\ne0$ force the orthogonal shift of [Arrow](Arrow.md) independently of the calibration. The rephasing below gives the **best** amplitude for
$$
U=(L-i\kappa)/(L+i\kappa),\quad \kappa>0 .
$$
Use the unit circle with normalized angular measure $dm$ and
$$
E(z)=i\kappa\frac{1+z}{1-z},\qquad
\tau(z)=\tanh(E(z)/2),\qquad w(z)=|\tau(z)|.
$$
The continuous values of $w$ at $1,-1$ are $1,0$. On the spectrum, $R=-i\tau$. Assume no endpoint eigenvectors of $D$, as holds in the faithful full standard model. The following is the sharp universal bound for silent nonnegative returns:
$$
\boxed{\displaystyle |s_{-1}|\le\eta_\kappa\|a\|\|b\|,\qquad
\eta_\kappa=\exp\int\log w\,dm
=u\left(\frac{\Gamma(u+1/2)}{\Gamma(u+1)}\right)^2,\quad
u=\frac{\kappa}{2\pi}.} \tag{1}
$$
For example $\eta_\pi=2/\pi$ and $\eta_{2\pi}=\pi/4$. It increases continuously from 0 to 1. We will give equality conditions, an attainable example, and a separate [noise calculation](Outer.md).

### Spectral factor

Use an analytic function $O$ with $O(0)>0$ and $|O|=w$ on the unit circle. There is a particularly regular choice. Write $O(z)=(1+z)h(z)$ and let $\ell=\log(w/|1+z|)$ on the circle. This real, conjugation-symmetric function extends smoothly. The zero of $\tau$ is simple, with limiting ratio $\kappa/4$ at $-1$, and $1-w$ vanishes to every order at $1$. If $\ell_j$ are its Fourier coefficients, set
$$
h(z)=\exp\left(\ell_0+2\sum_{j\ge1}\ell_j z^j\right) .
$$
Both $h$ and $1/h$ have absolutely summable Taylor series with real coefficients by smoothness. The boundary real part of the exponent is $\ell$. Since the mean logarithm of $|1+z|$ is zero, $O(0)=\eta_\kappa$. This is the elementary form of the outer spectral factor in prediction theory. Compare [Bingham on Szegő's theorem](https://arxiv.org/abs/1108.0368).

To evaluate (1), the distribution of $E$ is Cauchy with density $\kappa/\pi(E^2+\kappa^2)$. The mean of $\log(1+E^2/c^2)$ is $2\log(1+\kappa/c)$ for $c>0$, by differentiating in $c$ and fixing the limit at infinity. The mean of $\log |E|$ is $\log\kappa$ by inversion. In the Euler products for $\sinh(E/2)/(E/2)$ and $\cosh(E/2)$, pair the factors of scales $2\pi n$ and $2\pi(n-1/2)$. Their log differences all have one sign, so monotone convergence applies to the negatives. This gives
$$
\eta_\kappa=\frac{\kappa}{2}
 \lim_{N\to\infty}\prod_{n=1}^N
 \left(\frac{1+u/n}{1+u/(n-1/2)}\right)^2 .
$$
The gamma recurrence and the elementary gamma ratio limit give (1). Monotonicity and the two limits follow also directly by scaling the Cauchy variable.

### Remove the weight without losing the time orientation

Set $b_*=(iz\tau/\overline O)(U)b$ in spectral multiplier notation, assigning value zero on the kernel at $-1$. It is a contraction preserving the real form, isometric off the kernel. Then
$$
s_n=\langle b_*,U^{n+1}O(U)a\rangle .
$$
Since $h^{-1}$ is causal in the sense of having only nonnegative powers, silence implies $\langle b_*,U^j(1+U)a\rangle=0$ for $j>0$. The projection of $b_*$ onto the strict positive tail of $a$ is therefore an alternating eigenvector by [Alternating](formal/Alternating.lean). That projection is zero. Indeed the tail contains the entire $-1$ component **of $a$** by Cesàro averaging the strict powers of $-U$, and no other independent $-1$ component. The rephasing makes $b_*$ orthogonal to that eigenspace. Equivalently pair the projected eigenvector with $b_*$ itself. Consequently
$$
s_{-1}=\eta_\kappa\langle b_*,a\rangle,\qquad
\langle b_*,U^j a\rangle=0\quad(j>0).
$$
This proves (1). With norms at most one, choose the sign so $\alpha=s_{-1}>0$. For $e$ equal to the normalized innovation of $a$,
$$
\|U^j a-U^j e\|^2+\|U^j b_*-U^j e\|^2
\le4(1-\sqrt{\alpha/\eta_\kappa})\qquad(j\in\mathbb Z).
$$
Use [PortAnchor](formal/PortAnchor.lean) on $a,b_*$. In particular exact equality forces $a=b_*=e$. Conversely on any bilateral clock sector the spectrum on $e$ is Haar, so the rephasing is invertible there and equality is attained.

## Two very different realizations

Use the real part of $L^2(dm)$ specified by $f(\bar z)=\overline{f(z)}$, with $U$ multiplication by $z$. Take
$$
a=1,\qquad b(z)=-i\bar z\,\overline{O(z)}/\tau(z).
$$
Both are unimodular almost everywhere. The seed response is (1), and all the forbidden powers vanish.

**Mixture.** In the qubit construction of [Arrow](Arrow.md) use one independent plane per conjugate pair, with populations $(1+\tau)/2,(1-\tau)/2$ and the indicated phases. Every probe remains binary. The state is faithful almost everywhere. Sector resolution can still expose cancellations. Changing the filter has not removed this rival.

**Canonical commutation relations.** Alternatively realize the same covariance as Gaussian fields. On the complex one-particle space use the real-linear embedding $f\mapsto(1+D)^{1/2}f$. Its scalar product on real vectors is $g+ic$. The bosonic vacuum fields have symmetrized covariance $g$ and scalar commutator $2ic$. Positivity follows from $1\pm D\ge0$. Their exponentials are bounded Weyl observables. Neither ordered weight has a kernel in this example, so the embedded real space is standard. Indeed its complex span is dense, and injectivity makes its intersection with its imaginary multiple trivial. The isometric real image is closed. The Fock vacuum is cyclic and separating for the corresponding Weyl algebra.

For $A_+=H^2$ and $B_-=b\,\overline{H^2}$, always taking the indicated real forms, **each is the other's symplectic orthogonal in the real fluctuation space**. To see the first direction, $c(y,A_+)=0$ iff $i\tau y=\bar z\,\overline g$ for some $g\in H^2$. Then $|g/O|$ is square integrable and $g/O\in H^2$. Indeed first divide by $h$, then divide by $1+z$. Negative Fourier coefficients of the quotient would have constant alternating magnitude and hence must vanish. This gives $y\in B_-$. Conversely, $c(B_-,x)=0$ iff $zO x$ has strictly positive powers only, so $O x\in H^2$ and the same division gives $x\in A_+$. This direct second argument is needed because the inverse of the symplectic form is unbounded. The Weyl algebras of the two sides commute. The field quadratures need not be binary. Here the scalar commutator is an operator identity by construction.

For $t\ge0$, multiplication by $e^{itE(z)}$ takes $H^2$ into itself because it is bounded analytic in the disk. Negative $t$ preserve the other side in the opposite direction. The one-sided powers and the corresponding continuous half-orbits have the same closed span by the resolvent argument in [CausalLine](CausalLine.md). The distinction between a linear shift and a physical operation on an algebra remains important. The stronger test there uses the full observable data.

The Hilbert-space innovation, alternating-mode elimination and stability after rephasing are machine checked in the cited files. The analytic multiplier construction, gamma evaluation, Hardy division, and Gaussian representation are written proofs. [Numerical checks](checks/outer.py) compare the spectral integral, its closed form and the noisy extremizers.
