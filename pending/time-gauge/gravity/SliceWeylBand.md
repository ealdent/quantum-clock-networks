# What a moving gravitational reference costs

**Result.** A spatial reference can enforce exact total momentum zero and retain every equal-time commutator in the selected gravitational wave sector. The reference also has a Hamiltonian. With the specific encoding below the same neutral measurements cease to commute at certain spacelike separations as soon as the reference energy is included. We prove this in the linearized theory with no extra field species.

Import [SliceWeylBand](SliceWeylBand.lean), namespace `ADM.Slice.Tidal.Recoil`. Times in this test are conformal times, and the field units omit \(\sqrt\hbar/(2a^3)\) at each endpoint. Restoring these nonzero factors preserves the distinction for \(\hbar>0\).

## Two descriptions on the same neutral subspace

Reserve the gravitational modes on the three coordinate axes for implementing translations. In the [remaining wave sector](SliceWeylCompensate.md), denote the total lattice momentum of an occupation by \(P\) and its energy by \(E\). Add \(|P_i|\) gravitons of momentum \(-\operatorname{sgn}(P_i)e_i\) for each nonzero component. Removing all axis modes recovers the original occupation. In particular the empty state stays empty.

Write \(J\) for this isometry into the translation-neutral space. The preparation and measurement change the reference together with the other waves. On the encoded domain the number of **original** quanta is bounded for each vector. Reference occupation need not be bounded. The domain is dense in the image, which is a closed sector of the physical Hilbert space.

Let \(A_x\) be the smeared tidal reading at the reference time. On that image we compare
\[
 J e^{itE} A_x e^{-itE} J^*,\qquad
 J e^{it(E+\|P\|_1)} A_x e^{-it(E+\|P\|_1)} J^* .
\]
The first transports the unconstrained reading as a benchmark. The second uses the original free graviton Hamiltonian acting on **all** occupied modes. Its energy correction is fixed by the chosen encoding. See [`step_embedding` and `actual`](SliceWeylBandDynamics.lean).


## Which reading, which response

Take the electric Weyl component \(E_{00}\), with spatial indices starting at zero. In the two transverse directions multiply the test by \(2a_1^2\cos(y_1+y_2)\), where \(a_n\) are the Fourier coefficients of the real normalized probe along the normal axis. Center that normal profile at \(x\). [`sheet_support` and `sheet_transform`](SliceWeylBandSheet.lean) fix the support and coefficient of this real signed slab. Only \(k=(n,\sigma,\sigma)\), \(\sigma=\pm1\), survive. None lie on an axis. Translating the slab by \(x e_0\) multiplies the creation coefficient by \(e^{-inx}\).

For \(w_n=\sqrt{n^2+2}\) and \(b_n=a_n^2\), the [polarization sum](SliceWeylBandBase.lean) for each sign is \(2b_n b_1^2/w_n\). Summing both signs, dividing out \(a_1^4\) from the two smearings and taking the imaginary part of the vacuum commutator gives
\[
 C(x,t) =8 \sum_{n\in\mathbb Z} b_n\cos(nx)\,\frac{\sin(\Omega_n t)}{w_n}.
\]
This is [`commutator_eq`](SliceWeylBandMatrix.lean) with the normalization in [`calibrated`](SliceWeylBand.lean). The frequencies are \(\Omega_n=w_n\) in the benchmark and \(\Omega_n=w_n+|n|+2\) in the physical implementation. The extra term uses the energy on **one insertion from the vacuum**. For many original quanta the compensating cost uses their total momentum and need not be additive over them.


Suppose the normal profile has half-chord radius \(\delta\). The [benchmark](SliceWeylBandFree.lean) has an identically zero operator commutator whenever \(2\delta+|t|/2<|\sin(x/2)|\). For the physical implementation and \(2\delta<|\sin(x/2)|\), differentiating the absolutely convergent series at zero removes the benchmark term and gives
\[
 C'(x,0)=8\sum_n b_n\cos(nx)
   \left(\frac{|n|+2}{\sqrt{n^2+2}}-1\right).
\]
Subtracting one leaves the result unchanged there by compact support of the autocorrelation. The parenthesized sequence is square summable and has nonzero zeroth coefficient. A uniform bound on the second moment and the fixed mean force some of the signal outside a fixed central interval. The [exterior estimate](SliceWeylRecoil.md) gives explicit constants.

For every sufficiently thin positive-width probe in the constructed family, [`compensated`](SliceWeylBand.lean) finds a displacement with half-chord greater than a **fixed positive constant independent of width**. For all sufficiently small nonzero \(t\) at this displacement the benchmark operators commute while
\[
 C(x,t)/t > 4(\sqrt2-1).
\]
The displacement and the time neighborhood can depend on width. No spatial frequency cutoff, asymptotic expansion of the commutator, or distributional point limit is required.

## Interpretation

The reference occupies global modes, and each slab wraps two cycles. The test concerns neutral operators with these specific support labels. It provides no signal protocol between independent local laboratories. [Fewster and Loveridge](https://arxiv.org/abs/2611.21768) study microcausality relative to translation frames on Minkowski spacetime. [Fewster and collaborators](https://arxiv.org/abs/2403.11973) formulate joint invariant measurement algebras. Our mechanism here is the energy of a particular momentum-compensating occupation on a torus. We cannot infer a universal failure of locality from it.
