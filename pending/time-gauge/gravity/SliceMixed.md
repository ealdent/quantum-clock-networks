# Mixed derivatives of embeddings

`SliceMixed.lean` imports `SliceFrame` alone. All results are in `ADM.Slice`
and apply to arbitrary real normed spaces. No completeness or finite dimension
is required.

For `H : ℝ → E → F`, `mixed` takes joint smoothness at `(r,x)` and proves
\[
  \partial_r(D_x H)(r,x)=D_x(\partial_r H)(r,x)
\]
as an equality in the space of continuous linear maps from \(E\) to \(F\).
`mixed_two` needs only joint \(C^2\) regularity at that point. Its proof
tests each side on a spatial direction \(v\), identifies the partial
derivatives locally by the chain rule, then uses symmetry of the joint
second derivative on \((1,0)\) and \((0,v)\). `swap` specializes to real
parameters on both axes, still allowing vector-valued output.

For a jointly smooth family `Y : P → E → F`, `smooth_fderiv` keeps both
arguments free in the spatial derivative and `smooth_fderiv_param` freezes
the spatial argument. `smooth_deriv` and `smooth_deriv_param` give the
same rules for a real spatial argument. These are local calculus facts.
An application must still show that its family of embeddings is jointly
smooth at the relevant jet.
