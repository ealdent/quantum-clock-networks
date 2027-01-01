# A common finite cutoff for all regulated ADM products

Import `SplitFinite` and open `ADM.SplitWick.FiniteCut`. The sequence
`cutoff j` consists of finite sets of Fourier occupations. It is increasing,
contains the vacuum at every index, and eventually contains the support
of every fixed polynomial. In particular `eventually_proj` gives exact
eventual equality of the projected and original polynomial.

Write \(P_j\) for the occupation projection and \(A_j(e)\) for
`W.action e j`. The theorem `product_at` proves

\[
 \left(\prod_{e\in es} P_j A_j(e)P_j\right)v
 =\left(\prod_{e\in es} A_j(e)\right)v
\]

with the original list order, whenever both \(\mathrm{threshold}(v)\le j\)
and \(\sum_{e\in es}\mathrm{degree}(e)\le j\). Thus `uniform_product`
allows the expressions, coefficients and length of the list to depend
on the grid within the degree budget. The input threshold depends only
on its finite occupation support. For fixed lists, `eventually_product`
removes both inequalities. The one-factor and power versions are
`eventually_action` and `eventually_power`. The underlying result
`chart_product_at` also allows arbitrary same-grid charts with supplied
bounds on the lengths of their Wick words.

## Construction

Encode each occupation by the finite graph of its multiplicity function.
At index \(j\), seed the cutoff with the vacuum and every occupation whose
code is at most \(j\). Apply \(j\) successive enlargements using this grid's
field operators. Each enlargement keeps the current occupations and adds
all occupations occurring when any one field acts on any current basis
vector. The alphabet, input set and output supports are finite. Take the
union of these enlarged sets over all grid indices through \(j\) to get
monotonicity.

Each field application consumes one enlargement. The Wick recursion adds
a field to a shorter word or removes a contracted letter. Induction
therefore places the support of every word of length at most \(d\) inside
the next \(d\) enlargements. Scalar coefficients and sums introduce no
additional occupations. Every suffix of an operator product stays inside
the same cutoff, so each inserted projection acts identically on its
actual input.

The construction proves finite support and eventual equality. It gives
no practical bound on matrix size. The statement concerns fixed
polynomial inputs, or inputs whose support meets the displayed threshold.
It gives no uniform equality on the whole Hilbert space.
