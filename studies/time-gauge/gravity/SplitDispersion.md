# Axial quadratic coefficient on the periodic ADM lattice

Import `SplitDispersion` and open `ADM.Split.Dispersion`. For any grid size, let $u$ depend only on coordinate zero and let $v$ be arbitrary. The expression `direction u v` gives the variations
$$q=I+t\,\mathrm{diag}(0,u,-u),\qquad P=t\,\mathrm{diag}(0,v/2,-v/2).$$
With $h=2\pi/(n+1)$, write $D_r u(x)=(u(x+r e_0)-u(x-r e_0))/(2rh)$, using periodic site indices. The theorem `quadratic u v hu` computes the degree-two coefficient of the actual expanded uniform normal `grid n (normal 1)` on this line. It equals
$$\operatorname{mean}\left[\frac{v^2}{2}-2u D_1 D_1 u-\frac32(D_1u)(D_2u)\right].$$
The first term is kinetic. Both derivatives in $D_1D_1$ use radius one, so this operator samples offsets $0,\pm2$. The product of first differences retains radii one and two.

## Exact calculation

At each site write $D=1-t^2u^2$. With an arbitrary second derivative entry $J$ along the axis, `siteWith` gives the full response
$$t^2\left[D^2\left(\frac{v^2}{2}-2uJ\right)
-D\left(\frac32+\frac{t^2u^2}{2}\right)(D_1u)(D_2u)\right].$$
The cofactor diagonal is $(D,1-tu,1+tu)$. Direct finite sums in `DataAt.kinetic_exact` and `DataAt.potential_exact` retain each determinant and cofactor in the ADM expressions. The scalar proof `quadratic_of_line` identifies the degree-two homogeneous block from a factorization $t^2 f(t)$ by continuity at zero. No positivity of the metric along the whole line is required for this polynomial identity.

## Alternative second derivative

`normalWith L` substitutes a tensor of expressions $L$ solely for the second metric derivatives. `normalWith ddq` is definitionally `normal 1`. To apply `quadraticWith u v hu hJ`, supply `hJ : SecondAlong L u v J` proving that $L_{abij}$ reads $t J(x)\,\mathrm{pol}_{ij}$ for $a=b=0$ and zero otherwise. `secondAlong_ddq` verifies this premise for the original stencil. The result computes a finite classical coefficient and does not assert a continuum limit or a dispersion relation for quantized dynamics.

Replay in order with the existing `SplitFlatPair` and `SplitFlatDegree` imports available. The modules are `SplitDispersionBase`, `SplitDispersionCoeff`, `SplitDispersionTensor`, `SplitDispersionData`, `SplitDispersionField`, and `SplitDispersion`.
