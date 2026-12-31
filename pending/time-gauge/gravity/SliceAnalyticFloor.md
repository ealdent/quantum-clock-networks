# Return amplitudes relative to a lower energy bound

Let U be a strongly continuous unitary group with generator K in the
convention U′(0) = −iK. Fix any real lower bound c on its quadratic form
and an entire orbit y such that y(z+it) = U(t)y(z) and ‖y(0)‖ = 1.

The compensated response is F_c(z) = exp(cz) ⟨y(0), y(z)⟩. On the physical
time axis the extra factor is exp(ict), so the return probability is
unchanged. On the real axis the derivative of exp(2cr) ‖y(r)‖² equals

    2 exp(2cr) (c ‖y(r)‖² − Re⟨y(r), K y(r)⟩) ≤ 0.

Vertical translations preserve the norm. Hence |F_c(z)| ≤ 1 on the closed
right half-plane. For r ≥ 0 the real-axis estimate from `SliceAnalyticOrbit`
gives exp(−r(E−c)) ≤ |F_c(r)|, where E is the mean energy of y(0).
The cost therefore depends on energy above the chosen floor. The bound
need not be sharp if c lies strictly below the best lower bound.

This argument applies to the supplied entire orbit and a constant energy
offset. It does not establish invariance under arbitrary changes of lapse.
