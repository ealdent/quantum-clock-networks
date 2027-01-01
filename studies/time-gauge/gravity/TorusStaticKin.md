# The kinetic form at a constant torus metric

Import `TorusStaticKin`, namespace `ADM.Quantum.TorusStaticKin`. For any configuration `z : Q`, set \(q=(g\ z).q\), \(J=(g\ z).b=q^{-1}\), \(t=q:B\). Write \(\langle\cdot\rangle\) for the normalized torus average. Assume every spatial derivative of every entry of \(q\) vanishes. Positive definiteness is part of \(Q\). No smallness or isotropy restriction is needed.

For every smooth symmetric \(B\) with \(\sum_i\partial_i B^{ij}=0\), `kinetic_lower_bound` proves

\[
  \left\langle B:(qBq)-\tfrac12 t^2\right\rangle
  \ge -\tfrac16\langle t\rangle^2.
\]

Thus `kinetic_nonneg` needs only \(\langle t\rangle=0\) as its trace condition. The expression on the left is exactly `avg (LatticeLift.kin (g z).q B B)`.

## Proof

Set \(L f=J:D^2 f\) and \(D_f=(Lf)J-J(D^2f)J\). Commuting derivatives gives \(\operatorname{div} D_f=0\). Its metric trace is \(2Lf\), and its kinetic pairing with \(B\) is \(-B:D^2 f\), which averages to zero by integration by parts. Consequently \(A=B-D_f/2\) has the same integrated kinetic energy as \(B\) and has trace \(t-Lf\).

For each nonzero integer frequency \(p\), the multiplier of \(L\) is \(-p^T J p<0\). Invert it on a finite trigonometric approximation to \(t\) after removing the constant mode. Uniform approximation gives \(\langle(t-Lf)^2\rangle\le\langle t\rangle^2+\varepsilon\) for any \(\varepsilon>0\). The nonnegative metric norm of \(3A-(q:A)J\) gives the lower bound with \(\langle(t-Lf)^2\rangle\) in place of \(\langle t\rangle^2\). This proves the result without assuming Fourier regularity of \(B\) or solving an infinite series.

## Pointwise trace removal

Import `TorusStaticKinCoercive` for `trace_free_coercive`. When \(t=0\) pointwise and every absolute row sum of \(J\) is at most \(K\) at every point,
\[
  \langle B:B\rangle \le K^2 \langle \operatorname{kin}_q(B,B)\rangle .
\]
This estimate permits varying metrics and requires neither symmetry nor a divergence condition on \(B\). For constant metrics `trace_free_static` takes the maximum absolute row sum at the origin. For entrywise \(|J-I|\le n\), `trace_free_near` takes \(K=1+3n\).

## Sharpness

Import `TorusStaticKinSharp` for three checks. At a constant metric, `pure_trace` takes \(B=J\) with trace mean \(3\) and energy \(-3/2\), attaining the bound. For each nonzero lattice direction, `null_wave` gives a nonzero symmetric divergence-free tensor with zero mean trace and zero kinetic energy. With pointwise trace removal, `trace_free_pos` proves strict positivity for every nonzero tensor at any metric in \(Q\).
