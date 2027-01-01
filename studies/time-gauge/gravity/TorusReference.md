# The price of a phase reference in a binary measurement

In `ADM.Quantum.Reference`, take a complex Hilbert space \(X\) and an involutive real-linear isometry \(J\) with \(J(zx)=\bar zJx\) (`Reversal J`). The two hypotheses are a unit vector \(x\) and \(Jx\). The same reference is supplied in both cases. Its orientation parameter satisfies \(0\le p\le 1\).

Use `import TorusReference` for the general measurement interface. Its dependencies are `TorusReferenceBase` and `TorusReferenceContrast`. For the attained finite-state optimum use `import TorusReferenceMinimax`, which adds `TorusReferenceDistance` and `TorusReferenceOptimal`.

## Joint experiment

`Two X` is the Hilbert direct sum of two copies. Define
\[
J_2(v,w)=(Jw,Jv),\qquad
a_\pm=\sqrt{(1\pm p)/2},\qquad
\psi_p(x)=(a_+ x,a_- x).
\]
`prepare_norm` and `prepare_overlap` give \(\|\psi_p(x)\|=\|x\|\) and \(\langle\psi_p(x),J_2\psi_p(Jx)\rangle=\sqrt{1-p^2}\langle x,x\rangle\).

`Effect G` requires a bounded complex-linear self-adjoint operator whose Born form lies in \([0,\|v\|^2]\) for every vector. `Invariant J G` requires \(GJ_2=J_2G\). Define \(P_G(x)=\operatorname{Re}\langle\psi_p(x),G\psi_p(x)\rangle\). The first outcome predicts \(x\), so `worst J p G x` is \(\max(1-P_G(x),P_G(Jx))\).

* `Effect.first` compresses \(G\) to an effect \(F\) on the first copy. Swapping the two real reference amplitudes leaves every cross term unchanged. `contrast` proves
  \[
  P_G(x)-P_G(Jx)=p\bigl(B_F(x)-B_F(Jx)\bigr),\quad B_F(x)=\operatorname{Re}\langle x,Fx\rangle .
  \]
* `block h F` is \(\operatorname{diag}(F,JFJ)\). `block_effect` and `block_invariant` make it admissible. `block_prob` and `block_prob_rev` give
  \[
  P_G(x)=a_+^2 B_F(x)+a_-^2 B_F(Jx),\qquad
  P_G(Jx)=a_-^2 B_F(x)+a_+^2 B_F(Jx).
  \]
  Thus `contrast_iff` describes the entire attainable set of signed contrasts.
* `worst_lower` bounds every invariant test's worst error below by \((1-p)/2\). If both original error probabilities are at most \(\delta\), `worst_block_le` bounds the constructed test's worst error above by \((1-p)/2+(1+p)\delta/2\). This works with a single fixed test for every pair where that hypothesis holds. On Survey's Hilbert space, `born x F` is definitionally `Sample.ev x F`.

## Exact finite-state minimax result

For unit \(x,y\) put \(d(x,y)=\sqrt{1-|\langle x,y\rangle|^2}\). `Effect.contrast_abs` proves \(|B_F(x)-B_F(y)|\le d(x,y)\) directly. For positive difference \(b=B_F(x)-B_F(y)\), set \(a=1+b\), \(c=\langle x,y\rangle\). Subtracting Born values at \(ax-\bar c y\) and \(cx-ay\) gives \((a^2-|c|^2)b\), bounded above by \(\|ax-\bar c y\|^2\). Rearranging yields \((1+b)b^2\le (1+b)(1-|c|^2)\).

Apply this inequality to every rank-one projector to see that
\[
F_*=\tfrac12\bigl(I+d(x,y)^{-1}(|x\rangle\langle x|-|y\rangle\langle y|)\bigr)
\]
is an effect. At \(d=0\) define \(F_*=I/2\). `optimal_effect` checks positivity, the upper bound and self-adjointness including this case. For \(y=Jx\), `optimal_branches` gives probabilities \((1\pm p\,d(x,Jx))/2\) for the invariant block. `minimax` proves an attained minimum over all invariant joint effects,
\[
\min_G \max(1-P_G(x),P_G(Jx))
   =\frac{1-p\sqrt{1-|\langle x,Jx\rangle|^2}}{2}.
\]
No reference orientation (\(p=0\)) or coincident rays gives error \(1/2\). Orthogonal rays attain the universal lower bound at every \(p\). The optimizer may depend on the specified pair. Uniform recovery with unknown system parameters needs a separate choice of system measurement and control of its two error probabilities. The proof concerns the allowed effect algebra and imposes no laboratory implementation or locality requirement.
