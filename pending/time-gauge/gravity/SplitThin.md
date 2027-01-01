# An exact clock measurement with quadratically many active labels

Import `SplitThin`. For any [finite clock frame](SplitTimeFrame.md) with \(m\) distinct energies, [thin_nonempty](SplitThinConvex.lean) supplies nonnegative real weights \(p_a\) on the original labels. They sum to one and obey

\[
 \sum_a p_a\,\overline{e^{-\mathrm{i} E_i t_a}}\,
                 e^{-\mathrm{i} E_l t_a}=\delta_{il}.
\]

Write \(S=\{a:p_a>0\}\). The [support bound](SplitThinBase.lean) and [weight bound](SplitThinBound.lean) give

\[
 m\le |S|\le 2m^2+1,\qquad p_a\le 1/m\quad(m>0).
\]

Only the active labels are needed to realize the measurement. The construction can retain the times of the binary frame even when the gaps are incommensurate.

## Why both bounds hold

Each original label contributes a complex matrix of phase products, viewed as a vector in a real space of dimension \(2m^2\). The identity matrix is their equal-weight average. Carathéodory’s theorem gives a convex combination of at most \(2m^2+1\) matrices for that same point. The proof puts those coefficients on original labels, allowing repeated rows.

The weighted tick \(u_a\) has coordinates \(\sqrt{p_a}\,e^{-\mathrm{i}E_i t_a}\). The [active effects](SplitThin.lean) send \(c\) to \(\langle u_a,c\rangle u_a\). They are positive, sum to the identity, and have rank one for \(m>0\). Parseval applied to \(u_a\) itself gives \(\|u_a\|^4\le\|u_a\|^2\). Since \(\|u_a\|^2=m p_a\), each weight is at most \(1/m\) for positive dimension. Summing these bounds yields the lower bound on the active count.

The cap concerns the quadrature weights. It bounds a physical branch probability when the prepared state gives that probability equal to its quadrature weight. A general clock vector has outcome probability \(|\langle u_a,c\rangle|^2\) for unit \(c\). The existence theorem does not give an efficient algorithm for selecting the active labels or a bound on how large the chosen times can be.
