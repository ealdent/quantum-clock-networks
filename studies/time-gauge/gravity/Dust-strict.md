# Polynomial order for one generator

[DustStrict.lean](DustStrict.lean) works with a general differential
normal generator on the complex polynomial domain. The filtration
\(F_k\) consists of functions whose frozen derivative of order \(k\)
vanishes at every configuration and in every list of directions.
In this convention \(F_0=0\) and constants belong to \(F_1\).

Multiplication by the integrated potential raises order by at most one.
The mixed kinetic part lowers order, so \(H F_k\subseteq F_{k+1}\).
This upper bound needs no condition on the potential.

Suppose that at each configuration the potential Hessian has at least
one nonzero entry. If \(f,Hf\in F_{k+1}\), the kinetic bound puts
\(U f\) in \(F_{k+1}\). Wherever the potential has a nonzero first
derivative the product rule then forces the frozen derivative of order
\(k\) of \(f\) to vanish. To cover a stationary configuration \(q\),
choose \(v,w\) with \(D^2U(q)[v,w]\ne0\). A nonzero frozen coefficient
at \(q\) stays nonzero near zero along the variation with tangent \(v\)
by the frozen chain rule. The previous result would force \(DU[w]=0\)
all along this curve near zero, contradicting its nonzero derivative.
This argument applies separately to both real components of the wave.

Thus \(H(F_{k+1}\setminus F_k)\subseteq F_{k+2}\setminus F_{k+1}\).
All continuity and differentiation take place on real curves. No
topology on configuration space is required.
