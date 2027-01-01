# Sampling forces uniform local bounds

[InvariantVolumeGraphExact.lean](InvariantVolumeGraphExact.lean) and [InvariantVolumeGraphLocal.lean](InvariantVolumeGraphLocal.lean) use the sampling hypothesis in [HJSampling.lean](HJSampling.lean). A map \(q:\Omega\to Q\) samples smooth admissible ADM configurations. For **every** polynomial wave \(p\), the function \(w\mapsto p(q(w))\) belongs to \(L^2(\mu)\). The constant wave implies that \(\mu\) is finite. No injectivity, topology on \(Q\) or measurability of \(q\) itself is required.

The key theorem `Sampling.local_bound` in the namespace `ADM.Quantum.HJ.Oscillation` gives, for each local label \(a\),
\[
 \exists C_a<\infty,\quad \text{for almost every }w,\quad
 \forall x\in\mathbb T^3,\quad |a(q(w),x)|\le C_a.
\]
The exceptional set is independent of the spatial point. The same statement holds for any countable list of labels at once, with separate constants. In particular `all_partials` includes all orders of spatial derivatives of any fixed field. `density_bounds` supplies constants \(0<b\le v(q(w),x)\le c\) almost surely, uniformly in \(x\), for \(v=\sqrt{\det q}\). This follows by applying the estimate to both \(v\) and its reciprocal. `value_bound` and `wave_bound` give essential boundedness of each integrated atom and each polynomial wave.

## Why square integrability is this restrictive

The label algebra includes arbitrary prescribed smooth periodic coefficients, spatial derivatives, and inverse square roots of expressions positive on every admissible configuration. Those operations do substantial work in the proof. Finiteness of every power moment of a single random variable would give much less information.

1. [Cell](InvariantVolumeGraphCell.lean) bounds a point value of any local label by the average of another local label. In one periodic coordinate of length \(P=2\pi\), integrate the derivative of \(t f(t)\) to get
   \[
   f(0)\le P^{-1}\int_0^P[1+f^2+P(1+(f')^2)]\,dt.
   \]
   Iterate along the three axes and use translation invariance. A narrow spike in the original field is therefore controlled by a single polynomial observable involving derivatives.
2. Fix a centre \(\theta\), let \(r(x)=\sin(x_0-\theta)\), and consider the event \(E_n\) that \(|r a|>1\) somewhere within coordinate distance \(1/(n+1)\) of this centre. Suppose all these events have positive outer measure. [Thin](InvariantVolumeGraphThin.lean) produces a smooth function \(b\ge0\), positive off zero, satisfying \(b(t)\le \min(1,\mu(E_n)/(n+1))\) whenever \(|t|\le 1/(n+1)\). The construction restricts a smooth function on a narrow open subset of the plane to the horizontal axis.
3. [Crossing](InvariantVolumeGraphCrossing.lean) forms the admissible local label
   \[
   k=[(1-(ra)^2)^2+b(r)]^{-1/2}.
   \]
   At \(r=0\) its denominator before the square root is at least one. Elsewhere \(b(r)>0\). Each event forces a crossing \(|ra|=1\) by continuity along the first coordinate. At that point \(k^2=1/b(r)\). The square of the integrated majorant from step 1 is a single integrable random variable \(F\) with \(F\ge (n+1)/\mu(E_n)\) on each \(E_n\). [Test](InvariantVolumeGraphTest.lean) applies Markov's inequality to \(F\), giving \(\int F\,d\mu\ge n+1\) for every \(n\). Hence some \(E_n\) is null. This argument does not require measurability of those events.
4. The resulting local bound on \(|\sin t\,f(t)|\) also applies to the first two spatial derivatives of \(f\). [Line](InvariantVolumeGraphLine.lean) differentiates \(E(t)=\cos t\,f(t)-\sin t\,f'(t)\). Its derivative is \(-\sin t\,(f(t)+f''(t))\), bounded near zero by the weighted estimates. Starting from a nonzero anchor bounds \(E\) throughout a smaller interval and then \(f\) itself. A finite cover of the circle completes the proof.

## Consequence for the spatial graph

Let \(K\) denote the joint kernel of prescribed shifts, \(V=I[v]\) multiplication by total volume, and \(j\) the sampling map. The relation
\[
 G=\{(jp,jH_1 p):p\in K\}
\]
is defined even when \(j\) identifies distinct polynomials. For any interaction and cosmological constant, the unit-lapse normal \(H_1\) preserves \(K\). `closure_spatialGraph_exact` proves
\[
 \bigl[\forall p\in K,\ (0,jVp)\in\overline G\bigr]\quad\Longrightarrow\quad
 \overline G=\overline{jK}\times\overline{jK}.
\]
[The scalar-phase construction](InvariantVolume.lean) proves the premise, and [InvariantExact](InvariantExact.lean) combines both steps for every admitted sampler. [Trial](InvariantVolumeGraphTrial.lean) constructs \(q_n\in K\) with \(p-Vq_n=(1-V/c)^n p\) for an almost-sure volume upper bound \(c>0\). Positivity of \(V\) and dominated convergence give \(jVq_n\to jp\). [Graph](InvariantVolumeGraph.lean) then adds the vertical vector for \(q-H_1p\) to the graph point at \(p\). The product concerns the closure of the sampled spatial sector, which may be a proper subspace of \(L^2(\mu)\).

The full sampling hypothesis excludes ensembles with an unbounded sampled field amplitude or an unbounded total volume in essential range. A construction using such ensembles would have to revisit the common test domain or the representation. These estimates give no common constant over all labels, no operator-norm bound on the normal and no universal obstruction to other quantizations.
