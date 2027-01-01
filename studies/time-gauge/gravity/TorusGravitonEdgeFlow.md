# The real graviton phase between two times

Import `TorusGravitonEdgeFlow` and open `ADM.Quantum.Osgood.Pair.Edge`.
Take any signed frequency \(k\ne0\), real times \(x,t\) in either order,
and a real pair \((q,p)\ne(0,0)\) at time \(x\). The phase represents the
line through the pair, so changing its scale or reversing its sign leaves
the point on the circle unchanged.

## Transfer

Set \(\theta=k(e^{-x}-e^{-t})\), \(c=\cos\theta\), and \(s=\sin\theta\).
Undo the initial scale and shear, rotate, and restore the final scale and shear.
\[
 H_0=e^x q+p/k,\qquad P_0=e^{-x}p,\qquad
 H=H_0c+P_0s,\qquad P=P_0c-H_0s,
\]
\[
 Q(t)=e^{-t}H-P/k,\qquad R(t)=e^t P.
\]
Expanding gives \(Q=\mathtt{aa}\,q+\mathtt{bb}\,p\) and
\(R=\mathtt{cc}\,q+\mathtt{dd}\,p\), with all four entries evaluated
at \((k,x,t)\). The theorem `det hk x t` proves the determinant is one.
Thus `transfer_ne hk x t hp` keeps the output pair nonzero.
Differentiating at fixed \(k,x,q,p\) gives the equations proved by
`position_deriv` and `momentum_deriv`,
\[
 Q'=ke^{-3t}R,\qquad R'=-ke^t Q.
\]

## Projective phase

For nonzero pairs, `ray_eq_iff` gives
\[
 \operatorname{ray}(q,p)=\operatorname{ray}(u,v)
 \quad\Longleftrightarrow\quad qv=pu.
\]
By `ray_eq_iff_scale`, this holds exactly when \((u,v)=a(q,p)\) for
some nonzero real \(a\). The denominator \(Q-iR\) never vanishes, including
at times when one coordinate is zero. Its conjugate is \(Q+iR\), so
`phase_norm` and `phase_self` give
\[
 z(t)=\operatorname{phase}(k,x,t,q,p)=\frac{Q+iR}{Q-iR},
 \qquad |z(t)|=1,\qquad z(x)=\operatorname{ray}(q,p).
\]
For fixed initial data, `phase_continuous` and `phase_continuousOn`
prove joint continuity in \((k,x,t)\) on \(k\ne0\).
Using \(A+B=ke^t\) and \(A-B=ke^{-3t}\) from `TorusGravitonBase`,
`phase_deriv hk x t hp` proves
\[
 z'(t)=-i\bigl(2A(k,t)z(t)+B(k,t)(1+z(t)^2)\bigr).
\]
This is the Riccati motion on the boundary of the disk. The strict
interior condition in `Pair.Squeeze` excludes these unit-modulus solutions.
