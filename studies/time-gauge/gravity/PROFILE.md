# Metric dilation on physical tests

The free parameter in the variance translation group has a geometric normalization. This supplies a candidate conjugate observable. It does not establish that the physical constraints generate evolution in this parameter.

## From actual metric variations to variance

For the two-channel algebra of [TWO](TWO.md) let \(S\) substitute \(Y_f=X_f,\ M_f=-2\Lambda X_f\), with every negative weight set to zero. Write \(Q\) for the Wick polynomial map in [HalfVariance](HalfVariance.md), \(B=Q S\), and \(T\) for its polynomial variable. The test-to-physical map \(B\) is onto, with kernel exactly the linear span of the constraint images.

The operator \(R\) is the directional derivative at \(s=0\) under \(q\mapsto e^s q\), with scalar held fixed. It acts on functions on the configuration space. Both surviving types of label have weight \(3/4\). An infinitesimal dilation therefore rescales the half-density linearly, and the variance quadratically. Theorems in `ProfileScale` through `ProfileEuler` prove
\[
                B R p=\tfrac32 T\partial_T Bp .
\]
The argument only requires homogeneous labels and a projection with the stated scaling property. It differentiates before evaluating the Gaussian moments. No measure on smooth half-density profiles is assumed.

Choose a linear section \(\iota\) of \(S\). A weak lift of variance is \(V=\iota A_1 S\), using the directional integral operator of [HalfVariance](HalfVariance.md). Then \(B Vp=T Bp\). Here \(V\) denotes variance, distinct from geometric volume. The lift is defined on the full test space and respects the constraint kernel. It can change a representative without commuting with each individual constraint.

## A metric momentum, a failure, and a correction

If the bare momentum \(-iR\) is symmetric for a form \(F(Bp,Bq)\), then
\[
 F(a,b)=\overline{a(0)}b(0)F(1,1).
\]
`ProfileRaw.raw_collapse` (namespace `ProfileScale`) proves this without assuming positivity. The coefficient of the correction below depends on the chosen weight. For the exponential variance law \(e^{-T}dT\) on \(T>0\), take
\[
 A=-i R-\tfrac{3i}{4}(1-V),\qquad
 BAp=-\tfrac{3i}{2}\left(T\partial_T+\tfrac{1-T}{2}\right)Bp,\qquad
 B[A,V]p=-\tfrac{3i}{2} B Vp.
\]
`ProfileHilbert` and `TwoDilation` identify the closed operator graph with the self-adjoint generator of [HalfDilation](HalfDilation.md) at rate \(3/2\), including its domain. Geometric and calibrated matter sections give the same graph when \(\Lambda\ne0\). In the translated unit packet, the probability of \(\log T>r\) is \(\exp(-\exp(r+3s/2))\). Inverting this probability determines the external group parameter from ensemble statistics.

A faithful Hilbert norm on the linear quotient does not guarantee order on the original metric tests. The reciprocal metric contradiction in [RECIPROCAL](RECIPROCAL.md) applies to this two-channel choice. The stationary scalar construction in [HalfStationary](HalfStationary.md) changes the available observables and tests the same metric variation without the independent geometric channel.

`StationaryDilation` verifies the same quotient-level commutator, dense range, exact kernel and closed generator graph in the stationary case. This uses the original, order-preserving scalar section with no division by a cosmological constant.
