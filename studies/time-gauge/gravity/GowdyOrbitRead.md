# Which geometric profiles survive quantum averaging?

Import [SplitArealOrbit](SplitArealOrbit.lean) or [GowdyOrbitRead](GowdyOrbitRead.lean). The quantum statements use the completed translation-invariant space and [group-averaged histories](GowdyHistory.md) of the polarized torus model. They depend on this reduced description.

## Exact answer for this family of preparations

At a fixed launch area coordinate \(s>0\), let \(u,v\) be real \(2\pi\)-periodic \(C^1\) functions, and let \(b\ne0\) be the same known amplitude for both preparations. The normalized states constructed below satisfy
\[
 |\langle\Psi_b(v),\Psi_b(u)\rangle|^2=1
 \quad\Longleftrightarrow\quad
 \exists\,\delta,c\in\mathbb R\quad v(x)=u(x+\delta)+c\quad\text{for every }x.
\]
This is [`OrbitRead.same_ray`](GowdyOrbitReadExact.lean). In the equality case the chosen representative vectors coincide. For profiles outside that orbit, the squared overlap is strictly between zero and one at every nonzero finite amplitude. It tends to zero as \(b\to+\infty\). Distinct preparations need not be orthogonal.

A common translation is the residual spatial gauge transformation. An additive constant is invisible because the tower omits the homogeneous mode. That second loss is physical information omitted by the construction. If the mean is supplied separately, `add_mean` leaves only translation. Averaging one angle for each harmonic separately would discard relative phases. Here **one angle acts on the entire state**.

## From the metric to the labels

In the [vacuum development](SplitAreal.md), take the derivative of the squared length of the marked \(z\) circle with respect to orbit area at area one. `Areal.selected_eq` identifies this geometric profile with \(u=1+2a/p\). In the real Fourier basis normalized with \(dx\), put \(k=i+1\), and denote the two positive-frequency coefficients by \(u_{c,i},u_{s,i}\). The initial paired oscillator labels are
\[
 (0,X_i,0,Y_i)=\left(0,\frac{u_{c,i}}{\sqrt{sk}},0,\frac{u_{s,i}}{\sqrt{sk}}\right).
\]
[`ArealLabel.development`](GowdyArealLabel.lean) and `Areal.label_transfer` identify the classical Fourier snapshot at physical area \(r>0\) with the transfer used in the paired quantum evolution at \(T=sr\). `momentum_bound` gives
\[
 \sum_{i\in S} k^2(X_i^2+Y_i^2)\le s^{-1}\int_0^{2\pi}|u'(x)|^2\,dx
\]
for every finite set \(S\). These are the tower's units. The metric scale, orientation and homogeneous mode remain external to this encoding. Multiplying the labels by \(b\) is a choice of preparation. At fixed quantum units the large-amplitude limit increases resources.

## Why the projection retains relative phases

For each \(i\), let \(P_i=(X_i,Y_i)\) and let \(R_\alpha\) act by \((x,y)\mapsto(x\cos\alpha+y\sin\alpha,-x\sin\alpha+y\cos\alpha)\). Form a product of pure momentum coherent states with labels \(bP_i\). Average it over the single translation \(\theta\in[0,2\pi]\) with Haar probability, then normalize. Before normalization the projected vectors \(F_b\) obey
\[
 \langle F_b(P),F_b(P')\rangle
 =\frac1{2\pi}\int_0^{2\pi}\exp\left[-\frac{b^2}{4}\sum_i
 |P_i-R_{k\theta}P_i'|^2\right]d\theta .
\]
See [the finite construction](GowdyOrbitPack.lean) and [the norm limit](GowdyOrbitLimit.lean). The integral is positive. The finite states converge in norm over the directed set of finite supports at fixed amplitude. A sufficient condition if the amplitude also grows is that \(b^3\) times the omitted sum of squared labels tends to zero.

1. Fourier uniqueness and compactness give one finite set for which the squared distance is bounded below by \(\varepsilon>0\) at every angle whenever the profiles are inequivalent. Adding more harmonics preserves this bound. See [`finite_gap`](GowdyOrbitReadGap.lean).
2. If \(C\) bounds both weighted sums above and \(b\ge1\), the squared projection weights are at least \(e^{-C/4}/(2\pi b)\). The normalized squared overlap is at most
   \[
   (2\pi b)^2 \exp(C/2-b^2\varepsilon/2).
   \]
   The estimate holds in the completed space and on every finite support containing the separating set.
3. At a single nonzero amplitude an exact equality of rays would force equality at **every** amplitude. In the two-by-two matrix of mixed inner products with probe amplitude \(B\), choose \(bB=z^2\). [`OrbitCross.mixed`](GowdyOrbitCross.lean) factors the matrix into the Gram matrix at \(z\) times nonzero row and column factors. Collinearity forces zero determinant. [`propagate`](GowdyOrbitReadRigidity.lean) then gives unit overlap at all \(z\), contradicting the large-amplitude estimate for distinct shapes.

## The physical measurement

[`selectRay`](GowdyOrbitReadHistory.lean) selects the reference ray for \(v\), evolved from \(s\) to the specified area coordinate \(T\). The operator is an orthogonal projector. Its lift commutes with the history constraint and descends to the physical quotient. A history prepared with \(v\) is accepted with certainty. A history prepared with \(u\) is accepted with probability equal to the squared overlap at launch, independent of \(T\). `distinguish` and `reliable` prove the finite and limiting statements. This tests shape at a specified reading. It cannot by itself estimate the unknown reading.

The background is the reduced quantization of the gravitational wave sector, as studied by [Corichi, Cortez and Mena Marugán](https://arxiv.org/abs/gr-qc/0603006) [[1]](https://consensus.app/papers/corichi-cortez-quantum-gowdy-t3-model-a-unitary-description/w:970243b2-2109-4ac0-b010-ba5ffe3de730/?utm_source=chatgpt). [Torre](https://arxiv.org/abs/gr-qc/0508008) [[2]](https://consensus.app/papers/torre-observables-for-the-polarized-gowdy-model/w:7ac00943-e51d-47d2-891c-e8e810daa76e/?utm_source=chatgpt) treats the classical observables. These references orient the comparison. No priority claim is made for the orbit argument. The projection here imposes the residual translation constraint and the history construction uses the existing unitary propagator. Neither constructs a common kernel of all unreduced ADM generators.
