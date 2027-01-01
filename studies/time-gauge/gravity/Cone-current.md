# Conserved Klein–Gordon pairing on the time–shape plane

[ConeFields.lean](ConeFields.lean) takes two complex \(C^2\) fields \(f,g\) on \(\mathbb R^2\), with the same real \(v\) and real function \(U(t,x)\). Each satisfies

\[
f_{tt}=v^2 f_{xx}-Uf.
\]

Each field vanishes outside some fixed spatial interval on every bounded time interval. The interval may grow with the time bound. The results about the charge use no derivatives of \(U\) and impose no sign restriction on \(U\). Existence of solutions is a separate question.

## The conservation identity

[Local conservation](ConeLocal.lean) follows from the product rule. Write

\[
j=\bar f g_t-\overline{f_t}g,\qquad
b=v^2(\bar f g_x-\overline{f_x}g).
\]

The two potential terms cancel because \(U\) is real and common to the two equations. Thus \(\partial_t j=\partial_x b\). The outward spatial current uses the opposite sign to \(b\).

[The rectangle proof](ConeCurrent.lean) applies the fundamental theorem of calculus twice and Fubini on a compact rectangle. For any time order and \(\ell\le r\), `balance` proves

\[
\int_\ell^r j(t,x)\,dx-\int_\ell^r j(s,x)\,dx
=\int_s^t \big(b(u,r)-b(u,\ell)\big)\,du.
\]

Choosing both endpoints outside the common support throughout the rectangle makes the right side zero. Each boundary product contains an undifferentiated field, so no separate derivative support hypothesis enters. The theorem `conserved` gives the same charge \(Q(f,g)=\int_{\mathbb R} j(t,x)\,dx\) on every time slice.

## The positive sector and its limits

Choose a common real \(\kappa\ne0\), of either sign, and impose \(f_t(0,x)=(i\kappa-\tfrac12)f(0,x)\), and likewise for \(g\). [ConeSector.lean](ConeSector.lean) proves

\[
\frac{Q(f,g)}{2i\kappa}
=\int_{\mathbb R}\overline{f(0,x)}g(0,x)\,dx.
\]

The signed normalization cancels the signed initial current. For \(f=g\) the result is strictly positive if \(f(0,\cdot)\) is nonzero at any point. Consequently no later or earlier slice of that solution can vanish identically. This gives positivity of the integrated pairing. It makes no claim of pointwise positivity of the current or of conservation of the ordinary position norm at later times.

[ConeLinear.lean](ConeLinear.lean) proves closure of the selected solutions under complex linear combinations. [ConeInner.lean](ConeInner.lean) proves Hermitian symmetry, conjugate linearity on the left and linearity on the right. The resulting `semiCore` is positive semidefinite without any uniqueness assumption.

To obtain a genuine inner product on solution histories, `TraceInjective` requires that a selected solution whose initial field is zero is identically zero. A zero-data uniqueness theorem for the PDE suffices by `traceInjective_of_zero_data`. Under this hypothesis `snapshot_injective` gives injectivity of each spatial restriction within the selected sector. The explicit norm and pre-Hilbert structure are `normed` and `preHilbert`. The theorem `inner_is_pairing` identifies the inner product with the charge evaluated at an arbitrary time. No completeness, preferred choice of \(\kappa\), or identification with the full gravitational solution space is assumed.
