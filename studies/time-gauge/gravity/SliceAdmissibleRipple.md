# Nearby independent tangents on globally spacelike surfaces

Import `SliceAdmissibleRipple` and open `ADM.Slice.Endpoint.TwoSite.Ripple`. The four modules in dependency order are `SliceAdmissibleRippleBase`, `SliceAdmissibleRippleJets`, `SliceAdmissibleRippleBound`, `SliceAdmissibleRipple`.

For any marked point \(x\), write \(N=k+1\) and \(y_k=x+(\pi/N)e_0\). The sites are distinct modulo the torus periods for every \(k\), and \(y_k\to x\). Set
\[
 s_j(p)=\frac{\sin(2N(p_j-x_j))}{2N},\qquad
 M(p)=\tfrac12(1+\cos(N(p_0-x_0))),\qquad
 R(p)=M(p)U(s(p))+(1-M(p))W(s(p)).
\]
Doubling the sine frequency keeps its derivative positive in the first coordinate at the second site. Then \(s=0\) and \(Ds=I\) at both sites, while the mask equals one at the first and zero at the second. Thus \(R\) is a smooth periodic change, with jets exactly \((0,U)\) and \((0,W)\). Only the change needs to be periodic, so a covering map's affine spatial displacement survives.

In the coordinate sup norms, \(\|s\|\le 1/(2N)\), \(\|Ds\|\le1\), and \(\|DM\|\le N/2\). The potentially large derivative of the mask multiplies the small wave. Consequently `ripple_d_bound` gives \(\|DR\|\le\tfrac54(\|U\|+\|W\|)\). The convenient bound in `jet_bound` is \(2(\|U\|+\|W\|)\) for the entire jet.

`Margin F A` asks for a fixed positive radius around **each** jet of \(A\) inside the common patch. Neither \(A\) nor its derivative needs a global norm bound. `admissible` gives a single neighborhood of the increments, independent of position and frequency, such that every \(A+R\) is smooth with all jets in that patch. `approach ha hm x` gives a sequence of such surfaces for every pair \((L_1,L_2)\) near \((DA(x),DA(x))\), with left jet \((A(x),L_1)\) and right jets at \(y_k\) converging to \((A(x),L_2)\).

This is a first-jet statement. It does not assert uniform higher derivative bounds, global injectivity, or a uniform margin from pointwise openness alone. The two limiting jets belong to the same event. The argument gives no freedom to prescribe distant events independently.
