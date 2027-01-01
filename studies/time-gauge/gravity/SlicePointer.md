# One-qubit access to the two-time spatial metric

Import `SlicePointer`. The namespace is `ADM.Slice.Pointer`. Assume the atlas window `w` and `WaveBounds u a`. The system is the full translation-neutral Hilbert space of the reduced anti-Wick theory. Write \(Y\) for `Motion.Readout.meter a ρ 2 h`, \(R=U(t,r)\) for the actual propagator from \(r\) to \(t\), and \(G_t\) for `LocalForm.metric`, the evolved spatial 01 entry. In the time-zero picture the reading of \(Y\) at \(t\) equals \(g_tG_t\), where \(g_t>0\) is `NeutralPoint.gain`.

## Direct interference

For a Hermitian contraction \(A\), continuous functional calculus gives two unitaries
\[
U_\pm(A)=A\pm i\sqrt{1-A^2}.
\]
Prepare a qubit in port zero, split with a Hadamard, apply a randomly chosen \(U_\pm(Y)\) only in arm zero, propagate both arms by \(R\), then apply an independently chosen \(-i U_\pm(Y)\) only in arm one. Recombine and count both ports. The circuit is unitary on the two-port space. For each setting the instrument maps \(K_\pm=(U\pm V)/2\) for the two complete arm gates satisfy \(K_+^*K_+ + K_-^*K_-=1\) (`complete`). There is no postselection.

For normalized input \(x=U(r,0)v\) the first-port probability \(P_x\) obeys
\[
2P_x-1=\Im\langle RYx,YRx\rangle,\qquad
g_r g_t\langle v,[G_r,G_t]v\rangle=2i(2P_x-1).
\]
`signal_metric` and `observable` prove this identity and a nonzero bias for some unit input at every distinct nearby pair, using `Reduction.response`. `slab_signal` replaces the matrix element by the **full** product commutator on the embedded physical state for any two normalized antipodal slab readings. This step uses invariance of the physical subspace under each slab operator. A general compression need not preserve products.

## Fixed preparation and finite settings

Take a fixed nonzero launch parameter \(p\), and at \(r\) prepare the vacuum with the unitary pulse \(\exp(i q a pY/h)\). Let \(P\) be the direct first-port probability averaged over uniform \(0\le q\le1\). A second experiment needs only two inputs. Toss a fair coin. On heads apply the full pulse, and on tails leave the vacuum alone. Propagate and do a single Hadamard test of \(U_+(Y)\), inverting the bit on tails. Its probability \(B\) satisfies
\[
2B-1=\frac{ap}{h}(2P-1)
      =\tfrac12\,\text{Restart.response}.
\]
This is an exact derivative and integral identity (`mixed_eq`, `amplification`). The integrated full-slab commutator is measured by the same finite protocol (`slab_boost`). The integrated pulse generator has norm at most \(a|p|/h\) (`pulse_budget`). Thus the larger frequency gap comes with scale-dependent control.

For any launch and any \(0<L<\text{speed}/2\), `gaps` gives \(B-1/2\ge L(t-r)\) in chronological order. Both offsets vanish under exact commutation (`null`, `slab_null`). `experiment` and `separated` give one choice of \(p,L\), one common interval and one small-\(h\) threshold. The probability gaps are at least \(D=L|t-r|\) for the two-input experiment and \(Dh/(a|p|)\) for the direct experiment. With independent fresh trials and a known gap floor \(d>0\), reject fairness when the frequency is more than \(d/2\) from one half. \(N\ge 4/(\eta d^2)\) suffices to bound both error probabilities by \(\eta\) (`Contrast.budget`).

The protocol assumes coherent access to the stated functional-calculus gates, the pulse, vacuum preparation at the chosen start and calibrated propagation. It supplies a Hilbert-space instrument, without a local hardware implementation, a causal interpretation of the marked coordinates, or a claim about any field algebra outside this model. For forward experiments order the two times chronologically.

All eleven modules were checked individually by Lean with `-j2 --trust=0 -DwarningAsError=true` and local `#print axioms`.
A fresh import audit of all 102 named declarations, including abbreviations, found only `propext`, `Classical.choice` and `Quot.sound`.
