# A graviton vacuum launched at an unknown offset

In `ADM.Quantum.Osgood.Pair.Survey` let \(M_k(x,t)\) be the real
transfer matrix in `TorusGravitonEdgeFlow`, in the fixed reference
coordinates. The same vacuum is launched at any \(x\). Its complex
initial data are \((1,i)\). Write
\[
 (Q,P)^\top=M_k(x,t)(1,i)^\top,\qquad
 N=Q+iP,\quad D=Q-iP,\quad d=N/D .
\]
`TorusGravitonSurveyWaveBase` defines this `disk` coordinate directly
in the four entries of \(M\). At \(t=x\) it vanishes. For \(k\ne0\),
`disk_zero` identifies \(d(k,0,t)\) exactly with the earlier `v k t`.

`TorusGravitonSurveyWaveMode` derives
\[
 |D|^2-|N|^2=4\det M_k(x,t)=4 .
\]
Consequently \(|D|\ge2\), \(|d|<1\), and `disk_continuous` holds
jointly in signed nonzero frequency and both offsets.

`TorusGravitonSurveyWaveMotion` differentiates both real columns.
The resulting \(Q'=k e^{-3t}P\), \(P'=-k e^t Q\) give
\(N'=-i(AN+BD)\), \(D'=i(AD+BN)\). Thus `disk_motion` proves
\[
 \partial_t d=-i\,[2A(k,t)d+B(k,t)(1+d^2)] .
\]
The coefficients are those of `Squeeze.motion` at the absolute readout
offset \(t\). A shift of the argument of the old zero-launch solution
would change those coefficients.

`TorusGravitonSurveyWave` gives one `disk_radius` for \(|k|\ge b>0\)
and \(|x|,|t|\le a\). Replacing the sine, cosine and reciprocal frequency
by independent bounded coordinates gives a compact box and a finite upper
bound \(D_*\ge2\) on \(|D|\). On the actual matrices `disk_margin` gives
\((1-|d|)|D|^2\ge2\), so \(r=1-2/D_*^2<1\) works even with no upper
frequency cutoff. The result concerns the mode equation. Endpoint
identifiability and measurement errors require separate arguments.
