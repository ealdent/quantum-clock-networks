# A quadratic obstruction to constraint tangents

Import `SplitTaub` and use `ADM.Split.Taub`. Let \(P\) be a finite real block and \(z\) a stationary zero. The hypotheses are \(P(z)=0\) and \((\operatorname{traced}_x P)(z)=0\) for every direction \(x\). Write \(Q(v)\) for \((\texttt{FlatPair.degree}\ z\ 2\ P)(v)\), the degree-two coefficient of the shifted polynomial.

The homogeneous expansion gives an exact factorization
\[
 P(z+t u)=t^2 R(t,u),\qquad R(0,u)=Q(u).
\]
The finite sum defining \(R\) is jointly continuous, including at \(t=0\). Thus whenever \(u(t)\to v\) through nonzero parameters, `quadratic_limit` gives
\[
 \frac{P(z+t u(t))}{t^2}\longrightarrow Q(v).
\]
In particular \(Q(v)=0\) if constraint zeros occur arbitrarily close to the origin at nonzero parameters. The theorem `tangent_zero_of_filter` also handles discrete sequences and one-sided limits.

For \(y(0)=z\) and \(y'(0)=v\), take \(u(t)=(y(t)-z)/t\). The theorems `curve_limit` and `curve_zero` use only this first derivative. The variants ending in `_apply` take derivatives separately in each coordinate. No second derivative of the curve or rate of convergence of its secants is assumed.

The obstruction is uniform near each direction with \(Q(v)\ne0\). In a neighborhood of \((0,v)\), `cone_lower` gives \(|P(z+t u)|\ge t^2|Q(v)|/2\). Vanishing of the quadratic coefficient is necessary. It does not construct an integrating curve or give a neighborhood uniform over changing polynomials.
