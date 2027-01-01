# First-order de Sitter squeeze at signed frequency

`TorusGravitonImag.lean` imports `TorusGravitonWave`. All public declarations
are in `ADM.Quantum.Osgood.Pair`. For real time \(t\) and \(|k|\ge 1\), put
\(\theta=k(1-e^{-t})\), \(E=e^{i\theta}\), and \(c=\cosh t\).

The coefficient `waveCorrection` is
\[
 W=\frac{i(e^{-2i\theta}-e^t)}{2c^2}
  =\frac{\sin(2\theta)+i(\cos(2\theta)-e^t)}{2c^2}.
\]
The component identities are `waveCorrection_re` and `waveCorrection_im`.
In particular, the cosine has a positive sign and the exponential has a negative sign.

- `v_correction_scaled` proves \(|k|c\,|k(v+\tanh t)-W|\le 4\).
- `v_correction_bound` gives \(|k(v+\tanh t)-W|\le 4/|k|\).
- `v_first_order` gives \(|v+\tanh t-W/k|\le 4/(|k|^2 c)\).
- `imag_bound_global` proves
  \[
    \left|k\,\operatorname{Im}v-
      \frac{\cos(2\theta)-e^t}{2c^2}\right|\le\frac{4}{|k|}.
  \]
- `imag_bound` gives the requested existential estimate on \(|t|\le T\)
  for \(T\ge 0\). The proof uses \(C=4\) for positive \(T\) and \(C=0\)
  for the vacuum time alone.

## Derivation

Write \(D=q-ip\), \(Z=k(v+\tanh t)\), and \(P=\mathrm{waveP}(k,t)\).
The exact cancellation and the rotated coefficient satisfy
\[
 ZcD=\sin\theta+i\cos\theta-p,\qquad
 W(2c^2E)=\sin\theta+i\cos\theta-i e^t E.
\]
Here \(\sin\theta+i\cos\theta=iE^{-1}\), which fixes the phase sign.
Subtracting yields
\[
 k(Z-W)(2c^2E)=k(i e^t E-p)-Zc\,k(D-2cE).
\]
The explicit mode gives \(P=i(E-\sin\theta/k)\) and
\[
 k(i e^t E-p)=i e^t\sin\theta,\qquad
 k(D-2cE)=i e^{-t}\cos\theta-P-e^t\sin\theta.
\]
Since \(|P|\le 2\), the two errors are bounded by \(2c\) and
\(2c+2\le4c\), respectively. The Wronskian estimate `v_scaled_bound`
gives \(|Zc|\le 3/2\). Thus \(2c^2|k|\,|Z-W|\le 8c\). Dividing by
\(2c>0\) gives the scaled bound, and taking imaginary parts preserves
the signed multiplier \(k\). All estimates concern one mode.

## Verification

From this directory with the existing cache on `LEAN_PATH`, Lean 4.24.0
accepted the module with

```sh
lean -j2 --trust=0 -DwarningAsError=true -o TorusGravitonImag.olean TorusGravitonImag.lean
```

The seven theorem dependency reports each list only `propext`,
`Classical.choice`, and `Quot.sound`.
