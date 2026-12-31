# A time interval representation of the commutator

`SliceTimeTile` works with any complex Hilbert space \(E\). A `Regular G V` has
\(G(t)^*=G(t)\), \(G'(t)=V(t)\) in operator norm and continuous \(V\) on the
real line. All intervals use one Hilbert space
\[
 \mathcal T=L^2((-1,1]^2,du\,dv;E).
\]
Lebesgue measure has its ordinary normalization here, so the square has mass four.
No separability hypothesis on \(E\) is used.

For \(R>0\), \(a\in\mathbb R\), put \(p_t=(t-a)/(4R)\) and
\[
 H(u)=
 \begin{cases}
 G(a)&u\le0,\\
 4R\,V(a+4Ru)&u>0 .
 \end{cases}
 \qquad C(u,v)=[H(u),H(v)] .
\]
The unit-length interval \((-1,0]\) contributes exactly \(G(a)\).
On \(a\le t\le a+4R\) the fundamental theorem of calculus gives
\(\int_{-1}^{1}1_{u\le p_t}H(u)\,du=G(t)\), including both endpoints.

For \(z\in E\), the maps represented almost everywhere are
\[
 (L_t z)(u,v)=\sqrt R\,1_{u\le p_t}z,\qquad
 (B_t z)(u,v)=\frac{1_{v\le p_t}}{2\sqrt R}C(u,v)z .
\]
They are the continuous linear maps `left G V a R t` and `right G V a R t`
in `ADM.Slice.TimeTile`. The implementation uses a total choice of the
representing map. `left_rep` and `right_rep` prove existence on the indicated
domain. `Represents.unique` proves uniqueness.

The convention is conjugate-linear in the first argument. Since \(C^*=-C\),
the mixed difference doubles the pointwise product. Bochner integration over
the two independent coordinates gives, for \(r,t\) in the interval,
\[
 \langle L_r z,B_t w\rangle-\langle B_t z,L_r w\rangle
 =\langle z,[G(r),G(t)]w\rangle.
\]
This is `cross g hR hr ht z w`. With just one side, swapping the time arguments
leaves the inner product unchanged by `same_left` and `same_right`.

## Uniform estimates

On a compact interval containing \([a,a+4R]\), `bounds_over` supplies one
\(M>0\) bounding the rows with
\(\|H(u)\|\le 4RM\) for \(u>0\).
When both coordinates are nonpositive, \(C=0\). Otherwise at least one row has
the \(4R\) factor, giving \(\|C\|\le8RM^2\).
Hence \(\|L_t\|^2\le4R\) and \(\|B_t\|^2\le64M^4R\).
`budget_over` works for any compact containing interval, and `budget` treats
\(|a|\le5,\ 0<R\le1\) using \([-10,10]\).

Changing \(t\) alters an indicator on a strip of area at most
\(2|p_t-p_r|\). Consequently
\[
 \|L_t-L_r\|^2\le |t-r|/2,\qquad
 \|B_t-B_r\|^2\le 8M^4 |t-r|.
\]
`modulus` supplies one constant independent of the radius in the above range.
`left_continuous` and `right_continuous` give operator-norm continuity for
all real arguments at any fixed \(a\in\mathbb R\) and \(R>0\).
The bracket identity is asserted only for times in the calibration interval.

The construction supplies a time-dependent factorization of a given signal.
It does not choose spatial packets, patch intervals or construct fields
satisfying the quantum Einstein constraints.
