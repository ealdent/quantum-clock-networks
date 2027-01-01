# Recovering the scale momentum using radiation

[`propagates_iff`](GowdyVolumeUVInfer.lean) removes the independent momentum hypothesis from [the implementation theorem](GowdyVolumeUVUnique.md). Work on the signed scale line times the balanced radiation product. Assume a family of unitaries with composition, and require every one-pair unitary to have its prescribed evolved action at every pair of area slices. This already forces the entire momentum density of each state to be conserved, including for entangled states. The remaining freedom is exactly a momentum-dependent scalar phase at each endpoint. In particular [opposite volume changes](GowdyVolumeUVHigh.md) follow under these two assumptions alone.

## What carries the information

One slice's radiation algebra cannot distinguish arbitrary transformations on the scale factor. The [transported algebra](GowdyVolumeUVInferBase.lean) from other slices can. At reference slice 0 compare a level flip $R_n$ with the same flip transported from
$$
 s_n(p)=\log\left(1+\frac{p}{8\pi(n+1)}\right).
$$
The formula has positive argument for all sufficiently large $n$, for either sign of $p$. The two slices coalesce while the free phase difference stays finite. [At each nonzero momentum](GowdyVolumeUVRead.lean), acting on the vacuum gives $e^{ip/k} R_n\Omega$ up to vanishing norm error. The test uses no momentum-dependent choice of slice. On scale packet $f$ the [limiting matrix element](GowdyVolumeUVInferNorm.lean) against $f\otimes R_n\Omega$ is therefore
$$
   \int_{\mathbb R} e^{ip/k}|f(k)|^2\,dk.
$$

By composition, comparing two implementations gives a unitary commuting with every one of those probes. On $f\otimes v$ it acts as $g\otimes v$ for all radiation vectors $v$, by the one-slice commutant calculation. The matrix elements then coincide for $f$ and $g$. Knowing them for all $p$ [determines the measure](GowdyVolumeUVLawBase.lean) of $1/k$, and applying inversion again gives $|f|=|g|$ almost everywhere. [Linearity](GowdyVolumeUVOnly.lean) turns this into a single unimodular multiplier shared by all inputs. This argument never differentiates the unknown phases or assumes they are jointly measurable in time.

The coupling through $1/k$ in the probe law is supplied by the reduced model. The deduction concerns the implementations of that law. It neither derives the coupling from radiation alone nor provides a finite-bandwidth measurement procedure. Resolving arbitrarily short area intervals and arbitrarily high harmonics matters to this proof.
