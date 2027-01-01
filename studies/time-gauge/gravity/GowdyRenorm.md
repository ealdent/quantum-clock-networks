# Polarized Gowdy energy after subtracting the vacuum terms

The Lean entry point is `GowdyRenorm.lean` in `ADM.Gowdy.Renorm`.
There is one real mode at each positive frequency $k=n+1$.
The preparation area $s$ and all integration and observation areas are
strictly positive. The homogeneous degree of freedom is outside the sum.
A second independent real harmonic gives the sine/cosine multiplicity.

## Form and normalization

Use $p=tq'$, $y=\sqrt t\,q$ and $\pi=y'$. The transfer matrix
$M=\operatorname{scaled}(k,s,t)$ of `GowdyUV` acts on the normalized
initial variables $(Q,P)$ to produce
$(x,r)=(\sqrt k\,y,\pi/\sqrt k)$. In these coordinates the mode energy is

\[
 H_k(t)=\frac{p^2}{2t}+\frac{k^2tq^2}{2}
       =\frac{k}{2}\left[\left(r-\frac{x}{2kt}\right)^2+x^2\right].
\]

`mode_energy` and `raw_launch` prove this for the exact mode solutions.
`integrated_launch` identifies its integral with the integrated form
for either ordering of the endpoints.

`Form` has three real entries $(A,B,C)$ for the symmetrically ordered
expression $A Q^2+B(QP+PQ)+C P^2$. The corresponding real quadratic
symbol is `Form.eval`. In the convention $[Q,P]=i$ and
$a=(Q+iP)/\sqrt{2}$ the vacuum mean and coefficient of $(a^\dagger)^2$
are respectively

\[
 \mu=(A+C)/2,\qquad z=(A-C)/2+iB.
\]

`Form.mean` and `Form.pair` encode these two coefficients. In this
convention the squared norm of the two-particle contribution on a
normalized oscillator vacuum is $2|z|^2$. The results here are proved
at coefficient level. Operator domains and representations require a
separate argument.

## A forced inverse-frequency subtraction

Write $M=\begin{pmatrix}a&b\\c&d\end{pmatrix}$,
$X=a+ib$, $R=c+id$ and use the existing
$\alpha=(a+d+i(c-b))/2$, $\beta=(a-d+i(c+b))/2$.
For $w=X\overline\beta$, `mean_formula` gives the exact identity

\[
 \mu-\left(\frac{k}{2}+\frac1{16kt^2}\right)
 = k|\beta|^2+\frac{\Im w}{2t}+\frac{\Re w}{8kt^2}.
\]

For $s,t\ge \rho>0$ and $k\ge1$, put
$B_\rho=1/(8\rho^2)$ and $S_\rho=1+2B_\rho$.
The previous dynamical estimate supplies $|\beta|\le B_\rho/k^2$.
`GowdyRenormRows` bounds $|X|^2$, $|X|$ and $|\alpha|$ by $S_\rho$.
Consequently `mean_uniform` bounds the absolute value of the remainder by

\[
 k^{-2}\left(B_\rho^2+\frac{S_\rho B_\rho}{2\rho}
                         +\frac{S_\rho B_\rho}{8\rho^2}\right).
\]

`subtraction_iff` proves that subtracting $k/2+D/k$ gives a summable
sequence exactly when $D=1/(16t^2)$. Finite summable changes are still
possible. This uniqueness statement concerns only the displayed
two-term family and the chosen oscillator convention.

The determinant of the form is $k^2/4$, using $\det M=1$ and the
momentum shear. `pair_limit` proves

\[
 |z|^2=(\mu-k/2)(\mu+k/2)\longrightarrow\frac1{16t^2}.
\]

Hence the instantaneous pair coefficients have divergent square sum.
A scalar subtraction cannot alter the traceless part of a quadratic form.

## Why integration changes the answer

With a fixed preparation area the exact equations give $X'=kR$.
`pair_formula` and `endpoint_deriv` give

\[
 \begin{aligned}
 z &= k\beta\overline\alpha-\frac{XR}{4t}+\frac{X^2}{16kt^2},\\
 z &= W-E',\qquad
 W=k\beta\overline\alpha-\frac{X^2}{16kt^2},\qquad
 E=\frac{X^2}{8kt}.
 \end{aligned}
\]

The fast term is isolated without a large-$k$ ansatz. For $s,a,b\ge\rho$
the triangle inequality and the fundamental theorem of calculus yield

\[
 \left|\int_a^b z(t)\,dt\right|
 \le \frac{1}{k}
 \left[\left(B_\rho S_\rho+\frac{S_\rho}{16\rho^2}\right)|b-a|
             +\frac{S_\rho}{4\rho}\right].
\]

`integrated_pair_summable` proves square summability.
`integratedCounter_eq` and `integrated_subtraction_iff` establish the
corresponding subtraction for the mean,
$(b-a)k/2+(1/a-1/b)/(16k)$.
`mean_hasSum` permits integration of the summed renormalized means by a
summable majorant. `meanChange_deriv` recovers the summed instantaneous
renormalized mean.

## Regularity of the Hilbert-space response

`pairVector s a t` is an element of complex $L^2$ on the natural numbers
with counting measure. Its coordinates are the integrated pair
coefficients on $[a,t]$ with orientation, and its squared norm is
`pairPower s a t`. Both the vector and the scalar mean add on adjacent
intervals. For positive $s,a,t$,

\[
 \lim_{u\to t}\|\mathrm{pairVector}(s,a,u)
                   -\mathrm{pairVector}(s,a,t)\|=0,\qquad
 \lim_{u\to t,\ u\ne t}\frac{\mathrm{pairPower}(s,t,u)}{(u-t)^2}
 =+\infty .
\]

`pairVector_continuous` follows from a uniform summable bound on the
squares. Each finite projection has an ordinary derivative. Its squared
norm is a partial sum of instantaneous pair powers. These partial sums
are unbounded, so testing arbitrarily large finite projections gives
`slope_diverges` on the punctured neighborhood and
`pairVector_not_differentiable` at every positive area.

The calculation concerns the energy entering the change of the spatial
mean of the remaining metric variable. It gives no construction of a
pointwise renormalized metric, no control at zero area and no reduction
of unrestricted gravity.
