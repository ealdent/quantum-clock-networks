# Instantaneous energy expectations

`SliceNumerical.lean` imports `SliceGroup`. In `ADM.Slice.GroupLaw`,
`attains_between` and `attains_ordConnected` show that the attainable
values at each fixed time form an interval, possibly empty. The definition
of `Attains U t e` uses a unit input \(x\) with orbit derivative \(v\) at \(t\)
and \(e=-\operatorname{Im}\langle U(t)x,v\rangle\).
Only the two witnessing orbit derivatives and bounded complex linearity of
each \(U(s)\) enter the interval proof.

For witnesses \((x,v)\) and \((y,w)\), change the sign of \((y,w)\) if
needed to make \(\operatorname{Re}\langle x,y\rangle\ge0\). This preserves
the second expectation. Now \(X_r=(1-r)x+ry\) is nonzero throughout
\([0,1]\), since \(\operatorname{Re}\langle x,X_r\rangle\ge1-r\) and
\(X_1=y\). For any intermediate energy \(e\), the continuous function

\[
-\operatorname{Im}\langle U(t)X_r,(1-r)v+rw\rangle-e\|X_r\|^2
\]

has a zero by the intermediate value theorem. `Attains.scale` normalizes
the corresponding input.

`omit_at` gives the one-sided bound at a single time. `omit_dichotomy hu hm`
uses `GroupLaw.attains_translate` to transfer omission at any time to time
zero. These are statements about expectations. They imply neither that
endpoints are attained nor that the spectrum has no gaps.
