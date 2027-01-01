# Weak operator rates for metric readings

Import `SliceWeak` in the namespace `ADM.Slice`. For a bounded operator family \(Y(s)\) on a fixed complex Hilbert space, `WeakRate Y V t` means that every scalar matrix element \(\langle x,Y(s)y\rangle\) has derivative \(\langle x,Vy\rangle\) at \(t\), with one bounded operator \(V\). The vectorwise norm derivative `StrongRate` implies this via `StrongRate.weak`.

`Fits.weak_exceptions` proves that only countably many fit times can have a weak rate failing to commute with the reading. The exceptional set does not require choosing any derivative family. `Fits.countable_weak` and `Fits.countable_strong` specialize this to supplied rates. `Fits.weak_ae` and `Fits.strong_ae` give commutation almost everywhere for any atomless time measure when the respective fit and differentiation hypotheses hold almost everywhere. No continuity of the rate or separability of the Hilbert space is needed.

For the proof, stratify the times by integer upper bounds on the realization cost. Except for a countable union of right-isolated sets, a fit time admits an approach through its own cost stratum. For each fixed bounded cutoff test \(B\) at that time the existing geometric estimate gives
\[
 \|[B,Y(s)]\|^2\le C|s-t|^6,\qquad [B,Y(t)]=0 .
\]
The squared absolute slope of any scalar matrix element of this commutator is bounded by \(C\|x\|^2\|y\|^2|s-t|^4\) along the approach. Its derivative is zero. Moving the fixed operator to the first slot via \(B^*\) identifies this derivative with the corresponding element of \([B,V]\). The existing cutoff approximation then yields \([Y(t),V]=0\).

This argument uses the graph and spatial-integrability assumptions of `Fits`. It does not differentiate a product of varying weakly differentiable operators, and it does not cover derivative forms known only on an unbounded generator domain.
