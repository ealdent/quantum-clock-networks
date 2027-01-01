# Continuous readings and operator variance

`SliceContinuousMeter` and `SliceContinuousWeighted` work with a positive unital expectation \(A:C(\Omega,\mathbb R)\to B(E)_{\rm sa}\), real linear and continuous in norm. The parameter space is compact and the complex Hilbert space can have arbitrary dimension. Commutation of the readings is a conclusion under a zero-variance condition only.

Write \(D(f,g)=A(fg)-A(f)A(g)\) and \(V(f)=D(f,f)\). The verified bounds include

\[
 0\le V(f),\qquad
 \|D(f,g)\|^2\le\|V(f)\|\,\|V(g)\|,\qquad
 \|V(f^2)\|\le4\|f\|_\infty^2\|V(f)\|.
\]

Consequently \(V(f)=0\) implies \(A(fg)=A(f)A(g)=A(g)A(f)\) for every continuous real g. The proofs use quadratic forms of the actual bounded operators. They require no spectral measure, Hilbert-space dilation or simultaneous diagonalization.

## Why the positivity argument works

For nonnegative h, interpret the formal weighted squared length of \(fx-y\) by expanding the square and replacing each scalar coefficient a by \(A(ha)\) between its two Hilbert vectors. `variance_nonneg` verifies its positivity. Choose \(R>\|f\|_\infty\), use the two positive weights \(R\pm f\), and shift y by the opposite signed multiples of \(Rx\). Iteration gives a nonnegative polynomial in the number n of steps. After scaling y by n, the desired form is the leading coefficient. This is a finite algebraic induction followed by the Archimedean property of the reals.

Repeating the argument with one extra scalar function gives `pairVariance_nonneg` for \(fx+gy-z\). Centering at \(z=A(f)x+A(g)y\) and varying a real factor of x gives the covariance estimate by the discriminant. For the product estimate, split \(fgx-z=f(gx-y)+(fy-z)\), choose \(y=A(g)x\) and \(z=A(f)y\), then use the parallelogram identity and \(\|A(g)\|\le\|g\|_\infty\).

## Weighted readings

`Readout.weighted f h` is the self-adjoint operator
\[
 W_f(h)=A(fhf)-A(f)A(hf)-A(fh)A(f)+A(f)A(h)A(f).
\]
It is monotone in h, positive when h is nonnegative, and \(W_f(1)=V(f)\). If \(h\ge r>0\), then \(r\|V(f)\|\le\|W_f(h)\|\). This lets a strictly positive weighted test control ordinary variance. The results concern the given bounded continuous readouts. They do not construct an underlying probability space or assert that the full family is sharp.
