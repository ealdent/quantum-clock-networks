# Eventwise sharpness from weak continuity

In `ADM.Slice.Events` the readout `D : V → Readout Ω E` can depend on the ambient event. Fix a globally admitted embedded lift A, a point x, and the jet \(z=(Ax,dA_x)\). The hypothesis `SlopeWeak F D z` requires that for each nearby slope L, covector μ, and pair of Hilbert vectors v,w,
\[
 p\longmapsto \langle w,D(p)[N_\mu(p,L)]v\rangle
\]
is continuous at \(Ax\). No uniform modulus over L or across test vectors is required.

`Marks.sharp_at` proves that each continuous parameter reading constant on the fibers of the ambient metric and signed normal at z belongs to the sharp algebra of \(D(Ax)\). It assumes smooth periodic frames, a nonzero normalization h, exact marked tests and paired actions in the embedded class.

1. `EU.approach` produces embedded lifts with two separated sites. Both slopes can be chosen independently near \(dA_x\). The first event and slope are fixed exactly, while the second jet converges to the prescribed jet over that same event.
2. `slope_error` bounds the change caused by freezing the second slope in operator norm. This follows from contraction of every readout and continuity of the geometric normal row in the uniform norm on the compact label space. Combined with the hypothesis for a single fixed slope, `weak_normal` gives convergence of the second operator's matrix elements.
3. `commute_weak` transfers commutation with the fixed first operator by moving it onto one of the two test vectors. This avoids multiplying two weakly convergent operators. `Paired.near_readings` gives one commuting set of nearby normal readings.
4. `Marks.near_laws` gets the marked law on nearby slopes directly from the first site, with no limit. `signed_tests` and the signed six-direction reconstruction then give sharpness, allowing both normal orientations.

`SharpAt.mark_law` proves the converse at each jet using sharpness of just the outer factor. Consequently `Marks.exact_iff_sharp` characterizes exact mark tests when weak continuity holds at every hit event. The proof does not assume multiplicativity on readings that distinguish parameters having identical marked data, and makes no assertion about pairs of unrelated slices.
