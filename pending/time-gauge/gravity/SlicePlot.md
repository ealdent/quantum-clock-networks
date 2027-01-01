# Smooth deformations at finitely many spatial labels

Import `SlicePlot`. All results are in `ADM.Slice`. The conditions concern germs near a finite label set \(S\), with no norm imposed on the space of surfaces.

* `Good f S E` requires spatial smoothness and admissible first jets near each label. `Regular S B U` requires local smoothness of a \(B\)-valued spatial field. `Plot S Y p` requires joint smoothness on a neighborhood of every \((p,x)\) for \(x\in S\). These are neighborhood hypotheses even for smoothness of order infinity.
* `Plot.eventually_plot` and `Plot.eventually_good` intersect finitely many parameter neighborhoods. `Plot.comp`, `Plot.const`, `Plot.add`, `Plot.smul`, `Plot.line` and `Plot.linePlot` give the operations used for variations. The last takes a pair of plots and adds a line parameter as the second coordinate.
* `Plot.deform` preserves smoothness under the lapse and shift field when the base surface is good and the smearings are regular. `Plot.velocity` yields a regular spatial velocity. `Good.lapseOf`, `Good.shiftOf` and `Good.span` decompose any regular velocity by regular lapse and shift near all selected labels.

For a smooth curve \(Y(r)\), write \(U(y)=\partial_rY(r,y)|_{r=p}\). By symmetry of the joint Hessian, `jet_deriv` gives \(\partial_r(j^1Y)=j^1U\), including the spatial derivative in operator norm. Thus `deform_deriv` gives the exact variation
\[
\partial_r\mathcal D_{N,W}(Y(r))(x)\big|_p
= N(x)\,dn_{j^1Y(p)(x)}[j^1U(x)] + dU_x[W(x)] .
\]
`SameVelocity.deform` therefore preserves equality of first velocity germs for curves with the same base surface. `SameVelocity.deform_for` proves this equality even for arbitrary fixed smearings. Their regularity enters when the deformed curves themselves must be smooth plots. These results address surface calculus only.
