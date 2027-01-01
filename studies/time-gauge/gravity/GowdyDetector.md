# Recovering two areas from a gravitational wave

Consider the nonzero harmonics in [the polarized vacuum](GowdyGeometry.md).
Start the scaled oscillators in the same paired Gaussian at an unknown
positive area \(s\) and observe at another unknown positive area \(t\).
The units, spatial period \(2\pi\), field normalization and dynamics
are fixed. There is no assumption about their ordering.

[The physical measurement theorem](GowdyDetector.lean), in namespace
`ADM.Gowdy.Endpoints`, has two parts.

* Given \(s\), the probabilities from the unmodified preparation at
  each harmonic determine \(t\) uniquely.
* Without \(s\), three preparations at each frequency determine the
  ordered pair \((s,t)\), except that all pairs \((s,s)\) agree. This
  exception is necessary. Evolution across a zero interval is the
  identity at every starting point.

The data here are **probabilities** for perfectly calibrated experiments.
A single measurement of one state cannot achieve this identification.

## What the experiment measures

Let \(M_k(s,t)=\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)\)
be the determinant-one [transfer](GowdyUVStep.lean) of the scaled plane
\((x,r)=(\sqrt k\,y,\pi/\sqrt k)\), and
\(P_k=a^2+b^2\). For \(\ell=-1,0,1\) prepare the same
[canonical shear](GowdyPreparation.lean)
\((x,r)\mapsto(x,r+\ell x)\) on both real oscillators of harmonic \(k\).
The operator commutes with every pair rotation. It preserves the
[physical space](GowdyPhysical-notes.md).

For inclusion \(j\) of that space into the ambient Hilbert space,
let \(W\) be the unit momentum displacement on the first oscillator
of this pair. The binary effect is \(B^\dagger B\) with
\(B=(j+Wj)/2\). [QuantumInterference](QuantumInterference.lean)
checks the effect inequalities and expectation. The compression matters
because a single oscillator's Weyl displacement can leave the physical
space. By covariance, the displacement pulls back to
\((-b,a+\ell b)\). Its vacuum coefficient gives the exact probability
\[
 p_{k,\ell}=\tfrac12\left(1+\exp\left[-\tfrac14
      \left(b^2+(a+\ell b)^2\right)\right]\right).
\]
No setting uses \(s\) or \(t\). Three such numbers determine
\(a^2,b^2,ab\), hence \((a-ib)^2\), without choosing a sign.

## Separating the endpoints

Set \(A(z)=1/(8z^2)\), \(m=\min(s,t)\). The first ingredient is the
[quantitative expansion](GowdyExpansion.lean)
\[
 \left| k^2(P_k-1)-A(s)\cos(2k(t-s))+A(t)\right|
 \le \frac1k\left(\frac{|t-s|}{2m^4}+\frac1{8s^3}\right).
\]
[Recurrence](GowdyRecurrence.lean) supplies arbitrarily large integer
frequencies with cosine approaching 1, including at resonances.
The [upper limit](GowdyIdentification.lean) is therefore
\(\limsup k^2(P_k-1)=A(s)-A(t)\). If \(s\) is given this already
recovers \(t\). The formula tolerates \(o(k^{-2})\) errors in
\(P_k\). It gives no protection against arbitrary fixed measurement
noise in a high-frequency tail.

For unknown \(s\) we also need the [phase correction](GowdyPhaseLimit.lean)
\[
 w_k=e^{ik(t-s)}(a-ib),\qquad
 k(w_k-1)\longrightarrow-\frac{i}{8}(s^{-1}-t^{-1}).
\]
If two experiments have the same squared first rows, the ratio of
their squared rotating phases is a geometric sequence converging to
one. Its successive-term ratio must be one.
[Phase uniqueness](GowdyPhaseUnique.lean) then gives the same
\(s^{-1}-t^{-1}\) in both experiments. The first ingredient gives the
same \(s^{-2}-t^{-2}\). Division and addition determine both reciprocals
unless they coincide. [Endpoints](GowdyEndpoints.lean) proves both
directions, including the degenerate case.

## Sharp one-copy limitation

Use the unmodified physical vacuum prepared at \(s\).
With \(L(s;t,u)\) as in [the single-tower calculation](GowdyFock.md),
the [physical overlap](GowdyPhysicalOverlap.lean) is
\[
 |\langle\psi_{s,t},\psi_{s,u}\rangle|=e^{-2L(s;t,u)}.
\]
The factor of two comes from the sine and cosine pair. For \(t\ne u\),
passive identifiability forces \(L>0\), and summability gives \(L<\infty\).
For equal priors the exact least error over all binary effects on the
physical space is
\[
 0<\tfrac12(1-\sqrt{1-e^{-4L}})<\tfrac12 .
\]
Lean proves the lower bound and constructs a projector attaining it,
as in the [pure-state Helstrom formula](https://arxiv.org/pdf/0810.1970#page=6).
The projector may depend on the two candidate endpoints. The common
experiment above does not require knowing them.

The evolution law already uses a positive geometric area as its parameter.
These results concern inference of that parameter from wave correlations.
They do not derive the parameter or the quantum state from a generally
covariant quantum constraint.
