# Independent replication of the scalar bracket in arXiv:2106.07595

29 December 2026 • A. Alonso-Bardaji and D. Brizuela, [arXiv v2](https://arxiv.org/abs/2106.07595v2)

**Result.** Under (2)–(4), the massless specialization of [v2 (36)](https://arxiv.org/pdf/2106.07595v2#page=9) fails (37)–(38). The failure survives on a smooth patch where both constraints vanish. Reversing only the last scalar cross term, from $-C\phi'P_\phi$ to $+C\phi'P_\phi$ with $C=\sqrt{E^r}(E^r)'\lambda\sin(2\lambda K_\varphi)/(4(E^\varphi)^2)$, gives the claimed bracket identically. That positive term also follows from **v2** (44) and appears explicitly in [Alonso Bardaji’s 2023 thesis, (2.105b)](https://inspirehep.net/files/a19ae62cc4427583bb7ed65c7dbf8883#page=75), with a constant normalization.

## A constraint-satisfying counterexample

On an open interval inside $r>0$, use

$$
E^r=r,\qquad E^\varphi=1,\qquad K_r=0,\qquad K_\varphi=\pi/4,
\qquad \lambda=1,\qquad \phi=\mathrm{const},\qquad P_\phi=\sqrt{11}/2.
$$

Here $\beta=5/8$, $\mathcal D=0$ and $\mathcal H=(-12+1+11)/(16\sqrt r)=0$ pointwise. Choose real $N=\eta$, $M=r\eta$ for any nonzero smooth compactly supported $\eta$ on this interval. Then $W=NM'-N'M=\eta^2$. With the printed minus sign,

$$
\boxed{\{H[N],H[M]\}=-\frac{11}{16}\int\eta^2\,dr\ne 0,\qquad
D[\beta E^r(E^\varphi)^{-2}W]=0.}
$$

This is a local test of the constraint algebra, independent of behavior at a center or infinity. The cross term vanishes **in value** at these data. Its derivative with respect to $\phi'$ survives. Dropping it before varying would change the bracket. The same result holds with $P_\phi=0$, $\phi=(\sqrt{11}/2)\log r$ instead, testing the other kinetic term.

## Derivation

Use $X=E^r>0$, $Y=E^\varphi>0$, $p=K_r$, $k=K_\varphi$, $P=P_\phi$, $R=\sqrt X$, and write $v=X'$, $z=X''$, $w=Y'$, $t=k'$, $u=\phi'$. Subscripts on a local density are partial derivatives treating these variables and their derivatives as independent. A prime is a total radial derivative. For constant real $\lambda$ put

$$
\begin{gathered}
f=\sin(\lambda k)/\lambda,\quad g=\cos(\lambda k),\quad A=g^2,\quad b=fg,\quad
\alpha=v/(2Y),\quad Q=1+\lambda^2\alpha^2,\quad \Gamma=X/Y^2,\\
C=R v\lambda^2 b/(2Y^2),\quad
T=\frac{v^2}{8RY}-\frac{Rvw}{2Y^2}+\frac{Rz}{2Y},\qquad
U=\frac{P^2+X^2u^2}{2RY}.
\end{gathered}
$$

Here $g$ denotes $f_k$, distinct from the global factor called $g$ elsewhere in the article. The $\lambda=0$ expressions use the continuous limit. Set $V=0$ and retain **both** kinetic terms inside the cosine squared. With sign parameter $s$,

$$
G=-\frac{Y(1+f^2)}{2R}-2RpbQ+AT,\qquad
h_s=G+AU+sCuP,\qquad
d_g=-vp+Yt,\quad d=d_g+uP .
$$

Equation (36) has $s=-1$. The proposed coefficient of $Wd$ is $S=\Gamma AQ$.

### Poisson signs and smearing

[Equations (1)–(4), (8c)](https://arxiv.org/pdf/2106.07595v2#page=3) and [(19)](https://arxiv.org/pdf/2106.07595v2#page=5) give $H[N]=\int Nh\,dr$, $D[L]=\int Ld\,dr$, and $W=NM'-N'M$. The lapses are external test functions. In functional notation the bracket is

$$
\{F,J\}=\int(F_pJ_X+F_kJ_Y+F_\phi J_P-F_XJ_p-F_YJ_k-F_PJ_\phi)\,dr.
$$

Thus $D[L]$ acts on $X,k,\phi$ by $La'$ and on $p,Y,P$ by $(La)'$. This checks the relative sign. The cited equations have no freely adjustable $\epsilon$. If $\epsilon$ denotes the sign of $\{\phi,P\}=\epsilon\delta$, they set $\epsilon=+1$. Taking it negative could accommodate $s=-1$ only with a simultaneous change to $d_g-uP$, contrary to (3) and (4). An overall reversal of the bracket or of $W$ cannot turn the nonzero counterexample into zero.

Let $c=h_z$. In $\delta H[N]/\delta X=Nh_X-(Nh_v)' +(Nc)''$, the terms with lapse derivatives are $N'(-h_v+2c')+N''c$. The $Y$ and $\phi$ variations similarly give $-N'h_w$ and $-N'h_u$. All terms proportional to $NM$ cancel. Before integrating by parts the bracket integrand is

$$
W\,[h_p(-h_v+2c')-h_kh_w+h_uh_P]+W'h_pc .
$$

Consequently $\{H[N],H[M]\}=\int WB\,dr$ with

$$
B=h_p(c'-h_v)-c(h_p)'-h_kh_w+h_uh_P . \tag{1}
$$

For the example above $h_p=-5R/4$, $c=R/4$, $c'=h_v=1/(8R)$, $h_k=-2/R$, $h_w=-R/4$, $h_u=sRP/4$, $h_P=P/(2R)$. Thus the gravitational contribution to (1) is $5/32-1/2=-11/32$ and the scalar contribution is $s\,11/32$. The raw integrand for $s=-1$ is $-W-(5r/16)W'$. These numbers use the full variations, including the matter dependence in $h_k$.

### Arbitrary fields

Use $A_k=-2\lambda^2 b$, $b_k=2A-1$ and $\lambda^2 b^2=A(1-A)$. First $h_p=-2RbQ$, $c=RA/(2Y)$ and $h_w=-RAv/(2Y^2)$. For $G$ alone, $c'-G_v=-R\lambda^2 b\,d_g/Y^2$ and $-c(G_p)'-G_kG_w=\Gamma A(2A-1)Qd_g$. The latter uses $R\lambda^2 vT/Y^2=v(Q-1)/(2Y)+XQ'/Y$. Therefore $B[G]=Sd_g$.

Writing $J_*=\Gamma[A(1-A)+A^2(Q-1)]$, the additional terms in (1) are

$$
\begin{aligned}
-h_p(s C_v uP)-h_w(A_kU+sC_kuP)&=-2ACU+sJ_*uP,\\
h_uh_P&=2sACU+(\Gamma A^2+s^2C^2)uP .
\end{aligned}
$$

Since $\Gamma A^2+C^2+J_*=S$, the complete residual for an arbitrary constant $s$ is

$$
B_s-Sd=(s-1)(2ACU+J_*uP)+(s^2-1)C^2uP.
$$

Only $s=+1$ works for arbitrary data with these other coefficients held fixed. For the printed choice it factors as

$$
\boxed{B_{-}-Sd=-2\lambda^2\Gamma A
(fP+\alpha g X u)(fu+\alpha g P/X).} \tag{2}
$$

The defect is zero in vacuum and at $g=0$. At fixed fields its leading term is $-2\lambda^2\Gamma(kP+\alpha Xu)(ku+\alpha P/X)+O(\lambda^4)$, so if the expansion parameter is $\epsilon=\lambda^2$ the discrepancy is first order. At $\lambda=0$ the classical bracket (8c) is recovered. To keep both constraints zero for arbitrarily small nonzero $\lambda$, keep $X=r,Y=1,p=u=0$, choose fixed constant $k\ne0$ and let $P^2=(1+f^2)/A-1/4$ on $A>0$. Then (2) equals $-A\lambda\sin(2\lambda k)P^2/2=-\lambda^2 k(k^2+3/4)+O(\lambda^4)$.

An independent simple off-shell test uses $X=Y=\lambda=P=u=1$, $k=\pi/4$, $p=0$ with constant triads and constant $k$. Then $B_-=0$ while $Sd=1/2$. Even at $v=0$, $C_v$ contributes.

## Independent canonical-transformation check

For $f=f(k)$ and $g\ne0$, [v2 (42)](https://arxiv.org/pdf/2106.07595v2#page=10) sends $k\mapsto f$, $Y\mapsto Y/g$, leaving $X,p,\phi,P$ fixed and preserving $d$. The derivative $(Y/g)'=w/g-Yf_{kk}t/g^2$ is essential. Substitution in (5)–(6), with $G_0=-Y(1+f^2)/(2R)-2Rpb+AT$, gives

$$
g\widetilde h=G_0+AU-CYt,\qquad
\frac{Rv}{2Y^2}g f_{kk}=-C,\qquad G=G_0-Cvp.
$$

* [v2 (44)](https://arxiv.org/pdf/2106.07595v2#page=11) subtracts the $f_{kk}d$ term inside the parentheses. This gives $g\widetilde h+Cd=G+AU+CuP=h_+$. The $k'$ terms cancel. [v2 (35)](https://arxiv.org/pdf/2106.07595v2#page=9) instead contains $(vp+uP)g f_{kk}$ with the prefactor $Rv/(2Y^2)$, reproducing $h_-$. Its corresponding parenthesis would need $vp-uP$ for agreement here.
* The sign in (36) also follows from literal substitution of [v2 (34d,f)](https://arxiv.org/pdf/2106.07595v2#page=8) with its $w(E^r)=0$ into the $h_4$ term of [(21)](https://arxiv.org/pdf/2106.07595v2#page=5). With their global factor $A$ one has $h_4=-A_k/(2A)$, so $-RA v uP h_4/(2Y^2)=-CuP$. The direct check localizes the inconsistency without deciding which earlier expression first needs revision.

The calculation via (42) only applies where $g\ne0$. The local calculation (1)–(2) never divides by $g$ and also tests the zero of $\beta$.

## Reproduction and scope

Run [check_bracket.py](check_bracket.py) with Python and SymPy. The 38 exact checks include six diffeomorphism actions, general two-lapse Euler derivatives, both signs, an alternative scalar convention, the classical and vacuum limits, the fixed-$k$ family, (42)/(44), both kinetic tests, and direct variation. The code reduces trigonometric identities by polynomial division using $\sin^2+\cos^2=1$. No field equations or constraints are imposed in deriving (2).

```sh
uv run --no-project --with sympy==1.14.0 python check_bracket.py
```

As a separate check, on the first patch the Hamiltonian vector field of $H[M]$ has components

$$
\delta X=5RM/4,\quad \delta Y=2M/R,\quad \delta\phi=PM/(2R),\qquad
\delta p=(RM'/4)',\quad \delta k=-3M/(2R)+(RM/4)',\quad
\delta P=(sPRM/4)' .
$$

Differentiating the original density directly along this path gives $\delta h_s=11(s-1)M'/16$. Integrating $N\delta h_{-}$ yields the boxed example. As an exact finite-interval check, $N=(r-1)^3(2-r)^3$, $M=rN$ on $[1,2]$ give $-1/17472$. Their endpoint values and first two derivatives vanish. The smooth bump argument above avoids any endpoint regularity issue.

The finding concerns the displayed constant-scale massless Hamiltonian and the stated canonical algebra. It makes no inference about author intent, any published correction, other models or quantum dynamics. See [the Lean calculation](Radial-notes.md) for an independent finite-interval counterexample.
