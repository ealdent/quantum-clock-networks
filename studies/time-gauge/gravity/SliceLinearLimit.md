# How conformal separation affects affine closure tests

Import `SliceLinearLimit` and open `ADM.Slice.Accuracy.Limit`.
All six files use the existing `Accuracy.residual` on the common patch.

## What a binary test measures

For any frame \(f=(g,n,\mathrm{up})\) and \(c>0\), `family f hc` uses
\(f\) and \((c^2g,n/c,\mathrm{up}/c^2)\). Both have the original domain.
For \(c\ne1\), the two metrics and the two oriented normals differ at every
admissible jet. The `Cone.Label` map is injective whenever the patch is
nonempty. `flat_nonempty` supplies an explicit Minkowski instance.

For a test \(T=(z,k,m)\), write
\(b_T=m(z_2(\mathrm{up}_f(z)\,dx^k))\).
The two off-diagonal coefficients are
\(c^{-1}(1-c^{-1})b_T\) and \((c^{-1}-1)b_T\).
Any normalized pair of operator weights satisfies \(P_0P_1=P_1P_0\).
Consequently `residual_eq` gives the signed identity

\[
  \mathrm{residual}(T,P,i_0,h,v)
    =-h^2(1-c^{-1})^2 b_T\,P_0P_1v .
\]

It holds for all vectors, all common jets and both choices of domain chart.
The sign uses ordered commutator minus raised action.

## The exact cost of inversion

At any admissible jet and any of the three pulse axes, contracting with the
original metric against the pushed-forward spatial vector \((1,1,1)\)
gives \(b_T=1\). This choice is independent of \(c\). The single calibrated
test spans all coefficient rows. At \(h\ne0\), `calibrated_iff` says its
accuracy condition is precisely
\((1-c^{-1})^2\|P_0P_1\|\le\delta\).
For \(c\ne1\), `best_constant` gives the optimal inverse constant
\((1-c^{-1})^{-2}\) for any collection containing that test and satisfying
\(|b_T|\le1\). For a response budget \(M>0\), `small_errors` rules out
every coefficient below \(1/(M(1-c^{-1})^2)\) even at arbitrarily small
positive tolerances. `no_superlinear` rules out every \(o(\delta)\) bound
at fixed separation.

## Why uniformity fails

On the complex line take \(P_0=P_1=I/2\). The overlap stays \(1/4\) and
each effect is at least \(1/2\) in norm from any exact positive normalized
pair on that line at \(h\ne0\) and \(c\ne1\). For any positive tolerance
and fixed response budget, `near` proves that all sufficiently close
\(c>1\) pass every such finite test collection, even if the tests are
chosen after the geometry. `no_modulus` and `no_holder` exclude every
geometry-independent bound tending to zero for the product norm.

This concerns the specified centered affine probes with a uniform bound
on \(|b_T|\). Amplifying the readout by the reciprocal square of the
separation would violate that bound. The independent `SliceLinearLeak`
estimate starts from bounds on the compressed products themselves. This
example isolates the conditioning of deriving such bounds from metric
responses. The distinction between the geometries uses the marked frame
data. No quotient by an additional symmetry is taken.
