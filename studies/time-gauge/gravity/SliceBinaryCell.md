# Which partition gates remain sharp?

Import `SliceBinaryCell` and open `ADM.Slice.BinaryCell`. For a measurable set \(K\subset\mathbb R\), let \(P\) multiply by its indicator in the line Hilbert space and let \(Q=J^*P J\), where \(J\) includes the positive-frequency Hardy space. `Gate.unsharp_iff` gives
\[
 Q-Q^2\ne0
 \quad\Longleftrightarrow\quad
 \operatorname{vol}(K)>0\quad\text{and}\quad\operatorname{vol}(K^c)>0 .
\]
The equivalent operator hypotheses are \(P\ne0\) and \(P\ne I\). `proj_unsharp` applies to any single measurable tag cell. `event_unsharp_iff` covers every finite union of cells. `Gate.witness` supplies a unit vector in the strong domain of the positive generator with \(\|Qx\|^2<\operatorname{Re}\langle x,Qx\rangle\).

## Mechanism

Each translated full-space gate commutes with the original. If their compressions all coincided, the existing boosted approximation would give equality upstairs. Acting on a Gaussian nonzero almost everywhere gives a translation-invariant symbol modulo null sets. `rigid` uses Fubini to exchange shift and position. This permits each shift to have its own exceptional set. Fixing a good position then forces a constant symbol almost everywhere. Hence every nonconstant measurable self-adjoint multiplication operator has a moving compression. `Hardy.mobile_leaks` gives a nonzero intrinsic variance. The projection identity upstairs identifies it with \(Q-Q^2\).

## Explicit binary test

`tag η` is true for \(\eta\le0\). `P` is the corresponding `Cell.proj` and `Q` is its compression. `false_compress` gives \(I-Q\), `overlap` gives \(Q(I-Q)\ne0\), and `witness` detects the defect at finite generator norm. `Q_moving` also gives a positive linear lower bound on the commutator norm with its translated effect for arbitrarily small positive shifts. The product of effects here is an operator identity. Its interpretation as a sequential experiment would require an instrument.
