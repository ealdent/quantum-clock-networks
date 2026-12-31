# A single pure input realizes an interpolated detector amplitude

`ADM.Slice.Tidal.Fock.Thermal.range_convex` proves convexity over the reals of
\[
 \{\langle A v,B v\rangle:\|v\|=1\}
\]
for arbitrary complex linear maps \(A,B:E\to F\) between complex inner product
spaces. `range_convex_on` keeps the unit vector in any prescribed complex
submodule of \(E\). The spaces can have different dimensions and neither
boundedness of the maps nor completeness of their domains is required.

For two unit witnesses with distinct values \(p,q\), set \(z=ap+bq\) with
\(a,b>0\), \(a+b=1\). Subtract \(z\) times the domain inner product and
divide by \(p-q\). The resulting sesquilinear form \(Q\) takes diagonal
values \(b,-a\) at the two witnesses. Choose a nonzero complex coefficient
\(w\) for the second witness so the mixed term is real. This imposes just
one real linear condition on its two real coordinates. The diagonal along
the connecting segment is now a real quadratic with opposite endpoint
signs. Its root cannot be the zero vector because the two nonzero endpoint
vectors have opposite diagonal signs. Normalize that root to realize \(z\).

The statement concerns a single complex matrix amplitude. It gives an
exact pure witness for convex interpolation at the specified pair of maps.
It does not assert simultaneous interpolation for several independent
detectors or all observation times.
