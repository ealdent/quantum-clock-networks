# Eleven probabilities for an extremal clock, nineteen for an interior clock

Here are two complete small experiments in exact arithmetic. They identify the entire reachable model among **all** stationary rivals admitting the same kind of return test. In one clock the preparation is at a spectral edge. In the other it is strictly between observable levels. The data decide which situation holds even though conjugation can exchange top and bottom.

[Settings and numerical predictions](verification/return-schedule.csv) · [Matrix reconstruction](verification/return_schedule.py) · [General quadratic bound](RETURN-QUADRATIC.md) · [Finite-precision warning](RETURN-DELAY.md#3-a-converse-for-experiments-with-this-delay-resource)

## 1. Two reference systems

Use $U_t=e^{-itH}$ and the chronological convention of [RETURN-TEST](RETURN-TEST.md). The first basis vector $g$ has energy zero. The remaining energies in order are $(1,3)$ in dimension three and $(-2,1,3)$ in dimension four. Take $x$ to be the unit equal superposition of all excited axes (meaning all axes other than $g$, including the negative-energy axis), and $y$ the normalized difference of the first two of those axes. Project onto the span of $(g+x)/\sqrt2$ and $y$.

Put $l=d-1$, $s=\pi/\sqrt{17}$, $a=\pi/4$, $b=\pi/2$. Every entry includes a final yes to the calibrated input-ray test. Write $A$ for all yes beforehand and $B$ for first no and then yes. The CSV dates are multiples of $\pi$ and the rows are in chronological order.

| Joint probabilities | Three levels | Four levels |
|---|---:|---:|
| $A(0)$ and $A(2\pi,0)$ | 2 | 2 |
| $A(qs,0)$ and $B(qs,0)$ for $1\le q\le 2l$ | 8 | 12 |
| $A(a,0,a)$ | 1 | 1 |
| $A(b,0,b)$, $A(a,0,b)$, $B(a,0,b)$ and $B(b,0,a)$ | 0 | 4 |
| **Total** | **11** | **19** |

The exact equalities below use the stated matrices and angles. The CSV is rounded for inspection. The count concerns distinct probabilities, not individual trials. It is a sufficient count, with no minimality claim.

## 2. Why the lags determine every first vector

For either model let $v=Pg$, $p=\|v\|^2$, $z(t,0)=\langle v,U_t v\rangle$. The first entry determines $p=1/2$. The second is $p^2$, so equality in Cauchy–Schwarz forces $U_{2\pi}v$ to be proportional to $v$. The overlap with the fixed $g$ is $p\ne0$, fixing that scalar to one. Thus the spectral measure of $v$ is on integer energies even in an unbounded competitor. This argument does not assume that unobserved subspaces are periodic.

Remove the known contribution $p^2$ from the $g$ component of the spectral measure. Any other zero-energy mass remains in the positive residual measure $\lambda$. The real part of the two-question amplitude follows from $2p\operatorname{Re} z=A+p^2-B$. Consequently all moments through degree $2l$ are known for the measure on $[-1,1]$ obtained by pushing $\lambda$ forward under $n\mapsto\cos(ns)$. Its total mass is $p-p^2$, and the $q$th Chebyshev polynomial integrates to $\operatorname{Re}z(qs,0)-p^2$.

The squared polynomial
$$
                 \left(\prod_{\omega\in\Omega}(X-\cos(\omega s))\right)^2
$$
has zero integral, where $\Omega=\{1,3\}$ or $\{1,2,3\}$. It is nonnegative and of degree $2l$. Thus the measure is on just those roots. The cosine map is injective on nonnegative integers by irrationality of $s/\pi$. A Vandermonde system fixes all weights at the absolute frequencies, including the absence of additional zero mass.

For a fixed absolute frequency with weight $w_j$, its signed difference $\lambda_j^+-\lambda_j^-$ lies between $-w_j$ and $w_j$. At $q=1$ for the three levels and $q=3$ for the four, every **signed reference** energy $E_j$ has $\sin(E_j q s)>0$. In the latter case $2\pi/3<3s<\pi$. The measured $A$ and known real part show
$$
                   |\operatorname{Im} z(qs,0)|
                         =\sum_j w_j |\sin(E_j q s)|.
$$
Equality in the triangle bound forces every weight onto one sign and the whole sign list to be the specified one or its simultaneous negative. No other split between positive and negative energies works. Choose the common orientation. All first vectors $P_tg=U_t v$ now have the reference complex Gram matrix at every lag.

## 3. Why three questions identify the rest

The span of $g$ and these first vectors has dimension $d$ and carries the same translations. It is identified isometrically even inside a larger rival. In that space the action of $P$ on $S=\operatorname{span}\{g,v\}$ is already fixed by $Pg=v$, $Pv=v$. It is the projection onto $v$. On $J=S^\perp$ **inside the identified space** only the compression remains unknown.

The projections to $J$ of $P_a g$ in dimension three, or of $P_a g,P_b g$ in dimension four, span $J$. Indeed including $v$ in the excited coordinates gives a Vandermonde matrix at the distinct phases $e^{-i E_j a}$, since $b=2a$ and every weight is nonzero. The diagonal amplitudes $z(t,0,t)=\|P P_t g\|^2$ are nonnegative, so $A$ gives them without a sign. In four dimensions the off-diagonal value is fixed by the three readings at the cross word and its reverse. Its two shorter anchors are
$$
                  u=z(0,b)=1/6,\qquad v_0=z(a,0)=1/4+i(1-\sqrt2)/12 .
$$
Their determinant $(1-\sqrt2)/72$ is nonzero. Subtracting the known $S$ contribution gives the entire Hermitian compression on $J$.

The resulting full compression is a projection in the reference. For a unit vector in the identified space the squared norm of its projected output is the expectation of that projection. The squared norm of the identified component already equals this expectation. There can be no remaining output into a larger space. Translations preserve the identified space too, so every future word and all its outcome probabilities are determined.

The argument also works for the two finite-dimensional examples in [the earlier grid check](RETURN-FINITE.md) since the first weights are all positive, the signed frequencies coincide and their off-diagonal determinant when needed is nonzero. The accompanying script reconstructs the seed in a fixed spectral phase convention, then compares unused schedules of lengths one through eleven. The larger design selected 390 and 411 probabilities there. This short design exploits the known period and the frequency sign relations of these particular examples.

