# An infinitesimal obstruction on smooth ADM geometries

Fix any probability law \(\mu\) on the smooth positive ADM configuration
space \(Q\) with its cylinder sigma-algebra. There is one smooth
volume-preserving spatial shear for which even weak covariance on a
single vector fails. No moments of metric derivatives, metric components
or inverse metric components are required.

## Bounded probes

Use [ShearDiagonal.lean](ShearDiagonal.lean) to choose frequencies \(k_j\)
so that
\[
 R_j(q)=2 k_j^{2(j+1)}
 \operatorname{avg}\!\left(\sin(k_j x_2)\frac{q_{02}(x)}{q_{00}(x)}\right)
 \longrightarrow 0\quad\mu\text{-almost surely}.
\]
The chart in the code permutes axes before taking the Fourier coefficient.
For the sparse shear \(\Phi_s\) constructed from this same sequence,
[ShearResponse.lean](ShearResponse.lean) proves exactly
\(R_j(\Phi_s^*q)=R_j(q)+s\) for every configuration and every real \(s\).

For any fixed real \(a\), put \(f_j=\sin(aR_j)\). Define
\(P_j=\mathbb E_\mu f_j^2\) and
\[
 L_j=\left.\frac{d}{ds}\mathbb E_\mu f_j(\Phi_s^*q)\right|_{s=0}
     =\mathbb E_\mu\, a\cos(aR_j).
\]
[ShearWeakProbe.lean](ShearWeakProbe.lean) proves both the pointwise
and integrated derivatives. The integrands are bounded by \(1\) and
\(|a|\), so \(P_j\to0\) and \(L_j\to a\) by dominated convergence.
For \(a\ne0\), every finite \(C\) eventually fails \(L_j^2\le C P_j\).
Taking \(a=1\) suffices throughout.

## Weak commutators and quantitative error

In [ShearWeakHilbert.lean](ShearWeakHilbert.lean) take any candidate
\(d=D\psi\) and probe vectors \(b_j\) with \(\|b_j\|^2\le P_j\). For
multiplication on a wave function the bound is an equality. If the inner
product is linear in its second argument, write
\[
 C_j=i\big(\langle d,b_j\rangle-\langle b_j,d\rangle\big).
\]
Cauchy–Schwarz gives \(|C_j|^2\le4\|d\|^2P_j\).
Consequently no \(d\) realizes \(C_j=L_j\) for every \(j\).
Changing sign is absorbed by \(d\mapsto-d\). Any proposed correction to
the generator is covered when it still gives one vector at this state
and must reproduce these commutators. No self-adjointness, products of
unbounded operators or finite-time covariance is assumed.

For every fixed \(B\) and \(\varepsilon<|a|\), all sufficiently late
probes satisfy \(|L_j-C_j|>\varepsilon\) uniformly over \(\|d\|\le B\)
and all allowed \(b_j\). The candidate may even change at each test.
The same bound holds for the state derivatives below.

## Unsharp measurements and differentiable state paths

The input is the common POVM interface in
[ShearCovariantMeasurement.lean](ShearCovariantMeasurement.lean).
It supplies probability laws on unit vectors and common sesquilinear
event forms. Write \(\mu_x\) for the extension with mass \(\|x\|^2\)
and \(F_f(x)=\int f\,d\mu_x\). Real polarization gives
\(B_f(x,y)=F_f(x+y)-F_f(x)-F_f(y)\).

[ShearWeakBorn.lean](ShearWeakBorn.lean) proves the key bound by summing
the nonnegative masses \(\mu_{t x+s y}(\{f=t\})\) over the values of a
simple function. The resulting quadratic in \(s\) has nonpositive
discriminant. Bounded approximation in
[ShearWeakPOVM.lean](ShearWeakPOVM.lean) yields, for measurable \(|f|\le1\),
\[
 |B_f(x,y)|^2\le4\|y\|^2F_{f^2}(x),\qquad
 F_f(x+s y)=F_f(x)+s B_f(x,y)+s^2 F_f(y).
\]
Any symmetric first-moment observable for \(f\) therefore satisfies the
probe-vector bound. [ShearWeakCurve.lean](ShearWeakCurve.lean) proves
the derivative along every norm-differentiable path with initial tangent
\(y\) is \(B_f(x,y)\).

In [ShearWeak.lean](ShearWeak.lean), `no_weak_observables` applies the
commutator obstruction directly to first-moment observables.
`variation_gap`, `no_povm_tangent` and `no_curve` need only event forms.
No norm-differentiable normalized state curve can match all first
derivatives of the unit-amplitude probes for the chosen shear.

The shear may depend on the preparation law. The result concerns
measurements supported on smooth ADM configurations with this required
infinitesimal action. It leaves open distributional geometries and
smaller classes of tested observables or spatial transformations.
