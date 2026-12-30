# When the first answer prepares the clock

Suppose we keep runs beginning with yes and want a no whenever the separation has magnitude at least $T>0$. Equal readings always give yes again. Use one time-translated projector and a stationary **simple ground**, with spectrum in angular frequencies $[0,B]$, $B>0$. Put $b=B/2$, $C=\cosh(bT)$, and $p=\Pr(\text{first yes})>0$.

The largest guaranteed **conditional** change probability over arbitrary delay magnitudes $|t|\ge T$ is
$$
                     1-C^{-2}=\tanh^2(BT/2).                      \tag{1}
$$
There is a preparation constraint with three cases.

| First yes probability | Can one approach (1)? | Can one attain it? |
|---|---|---|
| $0<p<1/(2C)$ | yes | no |
| $p=1/(2C)$ | yes | yes |
| $1/(2C)<p\le1$ | no, there is a strict gap | no |

The optimizer has point masses at **both** ends of the band and a continuous part reaching down to the ground. A prescribed nonzero spectral gap above the ground costs a strictly positive amount. With finitely many energy levels the guarantee on the full line is zero, even though the state might become orthogonal at some carefully chosen times. Keeping *every* first answer gives [a different optimum](ALARM.md).

## 1. The classical input

For a probability law $\sigma$ on $[-b,b]$ write $\phi(t)=\int e^{itx}d\sigma(x)$. The smallest possible $\sup_{|t|\ge T}|\phi(t)|$ is $1/C$. The equality transform is unique,
$$
       \phi_*(t)=\frac{\cos(b\sqrt{t^2-T^2})}{\cosh(bT)},          \tag{2}
$$
understood by its entire series. This envelope belongs to the older **van der Maas** optimization of out-of-band peaks. See [Barcilon and Temes, 1972](https://doi.org/10.1109/TCT.1972.1083478). The change of variables between spectra and time responses must preserve positivity to be useful here. We give a proof so the probability measure, endpoint masses and equality conditions in this application can be checked. Claims of a new scalar filter or a new Chebyshev inequality would be unwarranted.

**Bound.** Let $f(z)=\int\cos(zx)d\sigma(x)$. This is even and real on the line. The function $F(w)=f(\sqrt{w^2+T^2})$ is entire by evenness and satisfies $|F(w)|\le e^{b|\operatorname{Im}w|}$ since $|\operatorname{Im}\sqrt{w^2+T^2}|\le|\operatorname{Im}w|$. If $M=\sup_{|t|\ge T}|\phi(t)|$, then $|F(w)|\le M$ on the real axis. The residue theorem gives
$$
  \frac{F(iT)}{T\sinh(bT)}=
    \frac1b\sum_{j\in\mathbb Z}
     \frac{(-1)^jF(j\pi/b)}{(j\pi/b)^2+T^2}.                     \tag{3}
$$
Integrate $F(w)/((w^2+T^2)\sin(bw))$ around squares with vertical sides at $\pm(k+1/2)\pi/b$ and the same heights. The sine cancels the exponential growth up to a uniform factor and the quadratic denominator makes the integral tend to zero. The two residues at $\pm iT$ sum to the negative of the left side. Apply (3) also to $\cos(bw)$. Its right side has all positive summands. Comparison with $F(iT)=1$ yields $1\le M C$.

**Rigidity.** Equality requires $F(j\pi/b)=(-1)^j/C$ for all $j$. At
$$
                 t=\pm t_j,\qquad t_j=\sqrt{T^2+(j\pi/b)^2},
                      \quad j=0,1,\ldots ,
$$
the imaginary part of $\phi$ must then vanish. In fact a function $G$ bounded by a constant times $e^{b|\operatorname{Im}z|}$ and entire with these zeros is identically zero. Divide by
$$
              \sqrt{z^2-T^2}\,\sin(b\sqrt{z^2-T^2}).
$$
This entire denominator has exactly these simple zeros, including the removable square-root cases at $\pm T$. On the same expanding squares in the $z$ plane its magnitude is bounded below by a positive constant times $|z|e^{b|\operatorname{Im}z|}$, since the root can be taken as $z+O(1/|z|)$ there. The maximum principle makes the quotient zero. Apply this to the difference of $\phi$ and (2), whose growth follows from $|\operatorname{Im}\sqrt{z^2-T^2}|\le|\operatorname{Im}z|+T$. Fourier uniqueness fixes the whole law.

**Positivity and the endpoints.** Formula (2) is the normalized half trace of the matrix exponential of
$$
      b\left(\begin{pmatrix}it&0\\0&-it\end{pmatrix}
               +\begin{pmatrix}0&T\\T&0\end{pmatrix}\right).
$$
This follows by squaring the sum. Expand the exponential by inserting the off-diagonal matrix in the diagonal evolution over an interval of length $b$. In the half trace only even numbers of insertions survive. For $2j$ insertions the positive weight is $(bT)^{2j}/(2j)!$. The frequency is the integral of a sign starting equally at $+1,-1$ and switching at the ordered values of $2j$ independent uniform points in $[0,b]$. This follows by integrating the diagonal phases on the ordered simplex, whose volume is $b^{2j}/(2j)!$. The series converges absolutely on compact sets. The weights sum to $C$. In particular (2) is a probability transform. The zero-switch part gives exactly $1/(2C)$ at each endpoint. Every positive even number of switches gives an absolutely continuous distribution in the interior since the frequency is a nonconstant linear function of the switch times. The two-switch case already has full interior support.

## 2. From return amplitude to a stationary question

Given a yes, the unit vector is $\psi=Pg/\sqrt p$. Its probability of another yes after a shift is
$$
      \|P e^{itH}\psi\|^2\ \ge\ |\langle\psi,e^{it(H-bI)}\psi\rangle|^2
$$
since $P\psi=\psi$. The centered spectral distribution of $\psi$ is supported on $[-b,b]$ and has mass exactly $|\langle g,\psi\rangle|^2=p$ at $-b$. This last identity uses the **one-dimensional ground**. Apply section 1 for the upper bound (1). Conversely for any law there with mass $p>0$ at $-b$, use the multiplication operator $H=x+b$ on its $L^2$ space, take $g$ to be the normalized indicator of the lowest atom and project onto $\psi=1$. This makes the displayed inequality an equality at every time.

If (1) is attained the scalar spectral law has to be (2), hence $p=1/(2C)$. Even the projection on the cyclic space of $\psi$ is forced. At every $\pm t_j$ it must discard everything in the translate except the component along $\psi$. For a vector $u$ in its range orthogonal to $\psi$, the entire function $\langle u,e^{iz(H-bI)}\psi\rangle$ vanishes on all those points. Apply the same division argument. It vanishes identically. The span of all translates consequently sees only the rank-one question. Extra unobservable directions are unrestricted. The scalar bound still applies if only positive delays matter because the overlap magnitude is even. The projection rigidity argument here uses both signs.

**Fixed preparation probability.** For $0<p<1/(2C)$ choose $b'<b$ tending up to $b$ and take the corresponding optimal law on $[-b',b']$. Its lowest mass is $p'=1/(2\cosh(b'T))>p$. Convolve with a law that takes $-(b-b')$ with probability $p/p'$ and zero otherwise. This has support in the allowed band after convolution and exactly $p$ at $-b$. The extra Fourier factor has modulus at most one. Thus its guarantee approaches (1). The equality rule excludes actual attainment.

For $p>1/(2C)$, even the larger class of laws with **at least** $p$ at $-b$ is weakly compact. This follows from upper semicontinuity of the mass of a closed set. The supremum of the return amplitude magnitude is lower semicontinuous, hence has a minimizer in that class. The unique equality law is excluded. This proves a strict gap. The same compactness argument applies to a fixed missing interval just above $-b$, proving the assertion for a gapped ground. These gaps are existence statements. They need not be uniform as the constraint approaches the unconstrained optimizer.

This shows why a bound on the survival probability at a fixed time, as in [Bounds to unitary evolution](https://arxiv.org/abs/0705.1823), addresses a different question. The preparation probability, the entire exterior of a time interval, and the fact that the same question has to prepare and read out the state are active here.


## 3. How much predictive ambiguity survives every delay?

Apply the calculation to [NEXT](NEXT.md). Let $r^2$ be the squared unnormalized hidden component of a specified prefix. Assume the available hidden band is $[\Omega-b,\Omega+b]\subset(0,\infty)$. Compare completions keeping the **same whole evolution** and the calibrated blocks of the seed. Allow only its free projection $Q$ to vary, with extra degrees of freedom permitted. Then
$$
    \sup_{\text{such pairs}}\ \inf_{|t|\ge T}
            |p_+^{(1)}(t)-p_+^{(2)}(t)|
                  = r^2\tanh^2(bT).                               \tag{4}
$$
The probabilities are joint with the specified prefix. The supremum allows selection of the common hidden evolution within the band. For an already specified hidden evolution the right side is still an upper bound.

Indeed the most that changing $Q$ can do is reveal all the residual norm outside $D$. For $r>0$ this is bounded by
$$
 r^2\big(1-|\langle e,e^{itH_h}e\rangle|^2\big),\qquad e=Jy/r.
$$
The overlap is a band transform after a phase shift, giving the upper bound. Conversely embed $D$ as $D\otimes 1$ in $D\otimes L^2(\sigma_*)$ with $\sigma_*$ from (2), and use frequency $\Omega+x$ in the second factor. Take the free projections to be zero and identity. Their difference in the joint yes probability is $r^2(1-|\phi_*(t)|^2)$ for **every** such prefix at once. Both devices have identical prefix vectors and agree on ordered products through $2n$. Neither the preparation probability restriction in section 2 nor a ground at the edge of the auxiliary band is required for this hidden component.

For one specified lag instead of a uniform guarantee across delays, the optimum in the same comparison is
$$
                 r^2\sin^2\big(\min(\pi/2,b|t|)\big).              \tag{5}
$$
Use the minimum real part of the centered overlap for a short arc. Two equal-weight frequencies at $\Omega\pm\min(b,\pi/(2|t|))$ attain equality when $t\ne0$. At zero the value is zero. Thus (5) is also a lower bound on the width of [the full prediction interval](NEXT.md#2-exactly-one-lag) where even the hidden evolution may vary.

**A sharp example for the full width.** Fix $t>0$ and let $f=\pi/(4t)$. In the visible space take $g,e_1,e_2$ of energies $0,3f,5f$, set $a=(e_1+e_2)/\sqrt2$, $d=(e_1-e_2)/\sqrt2$, and calibrate
$$
            A=|(g+a)/\sqrt2\rangle\langle(g+a)/\sqrt2|
                         +\tfrac12|d\rangle\langle d|.
$$
Here $D$ is the line of $d$. Take yes at $2t$ then yes at zero, asking next at $t$. Immediately before the second yes the visible vector is $(g+i d)/2$. After it the visible part is $(g+a+i d)/4$ and $y=i d/4$. At the final question $e^{itH_V}x$ is orthogonal to $d$. In (2) of [NEXT](NEXT.md) there is therefore no visible-hidden cross term. The extrema use the smallest admissible $\|z\|$, which is $r\max(0,\cos(b|t|))$ for $b|t|\le\pi$ and zero for larger angles. Their difference is exactly (5). The specified labels need not be used in numerical order, as in the other record problems. The hidden band restriction in this example is on the unobserved space only.

The first identity (4) also explains how to guarantee a common disagreement over the entire exterior, sharpening constructions that work one lag at a time. Allowing the evolutions to differ can add further interference terms, so (4) does not claim an upper bound in that larger problem.

[Matrix checks](verification/next.py) include the finite-delay floor example. The scalar extremal function is classical. The preparation constraint, the distinction between the two comparisons of completions and the consequences for translated binary records are the proposed implications.

