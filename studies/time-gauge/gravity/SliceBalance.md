# Energy balance without regularity of the pulsed orbits

Import `SliceBalance`. In the namespace `ADM.Slice.GroupLaw`, `avgForm_balance hu hw hq x c` proves
\[
 \lim_{\delta\downarrow0}
 [A_\delta(Wx)+A_\delta(Rx)-2A_\delta(x)]=0,
 \qquad A_\delta(y)=\mathrm{avgForm}(U,c,y,\delta).
\]
Here \(U\) is a strongly continuous unitary group, \(W\) and \(R\) are mutually inverse unitaries, and \(c\) is any real number. Only \(x\) lies in the differentiable orbit domain. The extra hypothesis is `Quiet`, namely \(\|C_t\|/t\to0\) from the right for \(C_t=[R,U(-t)WU(t)]\).

## Exact cancellation

Set \(q=U(t)x\), \(z=U(-t)x\), \(a=RU(-t)Wq-x\), \(b=RU(t)Wx-x\), and \(F_t(y)=\operatorname{Im}\langle y,U(t)y\rangle\). Expanding inner products and using the two unitary inverses gives the Lean identity `Balance.identity`
\[
 F_t(Wx)+F_t(Rx)-2F_t(x)
  =\operatorname{Im}\big(\langle z-x,a\rangle+
    \langle b,q-x\rangle-\langle z,C_tx\rangle\big).
\]
The absolute value is at most
\[
 (\|a\|+\|b\|)\,\|q-x\|+\|C_t\|\,\|x\|^2.
\]
Strong continuity gives \(a,b\to0\), and \(\|q-x\|/t\) has finite right limit because \(x\) is differentiable. The displayed difference is therefore \(o(t)\). This step never differentiates \(U(t)Wx\) or \(U(t)Rx\).

## Averaging

The \(-2/\delta^2\) multiple of the integral of this difference over \([0,\delta]\) tends to zero. The three short orbit averages converge in norm to their initial vectors, so the constant energy shifts cancel by unitarity. No energy lower bound or domain preservation is needed for the balance. The proof does not assert separate limits of the two pulsed energies.
