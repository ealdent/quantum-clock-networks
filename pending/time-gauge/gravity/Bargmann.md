# Finite Bargmann coefficients and change of cutoff

Import `Bargmann` and open `ADM.Quantum.Bargmann`. The smaller import
`BargmannSelection` covers the calculus through the germ selection rule.
`BargmannCharge` adds real frequency characters. `BargmannInclusion` uses
`BargmannMatrix` for normalized occupation entries.

## Variables and ordering

For finite \(I\) the phase space is \(\mathbb R\times\mathbb C^I\).
`origin s` is \((s,0)\). Every derivative in a word holds \(s\) fixed.
For \(z_i=x_i+i y_i\),
\[
D_{i,\mathrm{true}}=\tfrac12(\partial_{x_i}+i\partial_{y_i}),\qquad
D_{i,\mathrm{false}}=\tfrac12(\partial_{x_i}-i\partial_{y_i}).
\]
Thus creation selects the \(\bar z_i\) coefficient and annihilation the
\(z_i\) coefficient. `jet (l :: w) f = D l (jet w f)`. All differentials
are real Fréchet derivatives. Holomorphicity is unnecessary.

`jet_regular` consumes one order of differentiability per label.
`jet_smooth` preserves smoothness at a point. `jet_congr` preserves
equality on a neighborhood, and `jet_congr_at` gives equality at the
point. `D_comm` follows from the symmetric real second derivative.
`jet_perm_fin` proves permutation invariance assuming only
\(C^{|w|}\) at that point. The induction propagates finite-order
regularity to a neighborhood for each word. It never assumes a common
neighborhood of infinite regularity. `jet_add`, `jet_const_mul`, and
`jet_conj` give complex linearity and conjugation with every label flipped.

## Selection

Let \(T_a(s,z)=(s,(a_i z_i)_i)\), with arbitrary complex \(a_i\).
`jet_twist` gives
\[
J_w(f\circ T_a)(x)=\chi_a(w)\,J_w f(T_a x),\qquad
\chi_a(w)=\prod_i\bar a_i^{n_i^+} a_i^{n_i^-}.
\]
Here \(n_i^+\) and \(n_i^-\) count creation and annihilation labels.
`selection_weight` proves vanishing at `origin s` whenever
\(f\circ T_a=b f\) as a germ there and \(\chi_a(w)\ne b\).
`selection` is the invariant case.

For \(a_i(t)=e^{it\mu_i}\), `charge_counts` and `char_phase` identify
the charge \(\sum_i\mu_i(n_i^- - n_i^+)\). `charge_selection` uses the
single time \(t=\pi/\mathrm{charge}\) to exclude every nonzero charge.
If all independent site phases act, `balanced` forces separate equality
of the two counts at each site. A shared rotation imposes only the
weighted condition.

## Compatible occupation entries

For an embedding \(e:I\hookrightarrow K\), `raise e` carries the clock
coordinate unchanged and extends the other coordinates by zero.
`raise_isometry` proves exact norm preservation, including the empty
index case. `raise_trans` and `twist_raise` prove compatibility with
composition and diagonal twists. The chain rule `jet_raise_fin` takes
a word to its image under `raiseLabel e`.

`weight_raise` proves invariance of the square root of the product
of occupation factorials. New modes contribute \(0!=1\).
`labels_raise` compares the chosen orderings by permutation. Together
these give `entry_raise`,
\[
\operatorname{entry}(f,s,e_*\mu,e_*\nu)
 =\operatorname{entry}(f\circ\operatorname{raise}(e),s,\mu,\nu).
\]
`entry_raise_fin` needs only as many derivatives as the total incoming
and outgoing occupation. `entry_raise_germ` accepts agreement near
the origin. `entry_common_cutoff` compares two different cutoffs and
enumerations through a common larger symbol germ and matching occupations.
This proves stability for compatible symbols. It leaves the existence
of such a family and bounds for infinite-dimensional operator limits
as separate questions.
