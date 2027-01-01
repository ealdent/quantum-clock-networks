# Regularity of the characteristic triangle

For a continuous complex field on the real plane, let
\[
T F(x,y)=\int_y^x\!da\int_y^a F(a,b)\,db .
\]
All intervals are signed. The following formulas hold for either order of the endpoints and on the diagonal.
\[
\partial_x TF=\int_y^x F(x,b)\,db,\qquad
\partial_y TF=-\int_y^x F(a,y)\,da,\qquad
\partial_x\partial_y TF=\partial_y\partial_x TF=-F.
\]

`ConeStrip.lean` first proves a joint Fréchet derivative for
\(S F(x,y)=\int_y^x F(a,y)\,da\) assuming only continuity of \(F\) and a continuous second-coordinate derivative \(G\). Its two coefficients are \(F(x,y)\) and \(S G(x,y)-F(y,y)\). The proof splits the increment into two moving endpoint intervals and a fixed interval where the parameter varies. Affine rescaling onto \([0,1]\) gives continuous coefficients, including for zero increments.

`ConeDeriv.lean` applies the strip result to the inner integral, whose second-coordinate derivative is \(-F\). The endpoint coefficients are continuous. `triangle_hasFDerivAt_diag` gives zero total derivative at \((x,x)\), complementing the zero value from `triangle_diag`. Theorems `triangle_dxy` and `triangle_dyx` give actual scalar derivatives in both orders directly from the fundamental theorem of calculus.

For every natural \(n\), `triangle_contDiff` takes \(C^n\) input to joint \(C^{n+1}\) output. The proof first shows the strip preserves \(C^n\) by induction using its derivative formula. Both triangle endpoint coefficients are strips up to sign and exchange of coordinates. The specializations `triangle_c1`, `triangle_c2` and `triangle_smooth` support regularity bootstrapping. Continuity alone gives the two mixed derivatives but makes no claim about pure second derivatives. No global bounds, decay conditions, or fixed-point existence assumptions enter these integral identities.
