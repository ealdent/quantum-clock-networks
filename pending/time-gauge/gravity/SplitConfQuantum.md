# A conformal lower bound and escape of the detected component

Import `SplitConfQuantum` and open `ADM.Split.FlatPair.Conformal`. For a smooth strictly positive metric factor \(w\), take the symmetric metric to be the samples of \(wI\). The raw momentum is arbitrary. Let \(f\) be any nonzero smooth real lapse, including a sign-changing lapse. Use the same width \(d\) for both canonical fields.

Write \(M=\operatorname{count}(n)\), \(h=\operatorname{mesh}(n)\), \(g=fw^6\), and \(x_i=\operatorname{walk}(x,i)\). For the displaced Wick normal column \(Y\), the exact packet pairing at \(n\ge20\) is

\[
 \langle\operatorname{packet}_x,Y\rangle
   =\frac{3d^2 M}{64h^2}\big[g(x_1)+g(x_2)\big].
\]

The general identity `packet_mixed` gives \((dM)^2/4\) times the mixed derivative at any raw background. The formula above follows by `conformal_mixed_eval`. It depends only on the symmetric metric.

The detector is the sum of the embedded packets with weights \(g(x)\), divided by \(M^{3/2}\sqrt{\operatorname{normMean}(g,n)}\). The denominator is positive eventually and the detector then has norm one. Its pairing with the corrected column is exactly \(a_n\operatorname{cost}(n,d)\) by `unit_response`, where

\[
 a_n = \frac{3}{128\pi^2}\,
   \frac{\operatorname{crossMean}(w,f,g;n)}
        {2\sqrt{\operatorname{normMean}(g,n)}}
 \longrightarrow A = \frac{3}{128\pi^2}\sqrt{\operatorname{avg}(g^2)}>0.
\]

The lower bound \((A/2)\operatorname{cost}(n,d)\) holds eventually for the Hilbert norm, uniformly in momentum, width, and every counterterm orthogonal to all packets. Scalar vacuum subtractions are included. The threshold depends on the fixed smooth fields.

Every fixed polynomial has uniformly bounded individual packet pairings. The weighted detector sum then has overlap of order at most \(M^{-1/2}\) on each such input. Density and eventual unit norm give weak convergence to zero. Consequently strong convergence of the corrected column to **any** Hilbert vector forces \(d^2\sqrt M(n+1)^2\to0\) along any refining family by `exit_raw`, `exit_for`, and `exit_scalar`. This is a necessary condition. Other components of the column may impose further conditions.
