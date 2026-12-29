# Volume time on a classical gravitational trajectory

Take a real branch of the [gradient solution](HJ-Phase.md) with \(3c^2/8=2\Lambda>0\). Set \(H=-c/4,\ a(t)=e^{Ht}\) and keep the scalar zero. Work on the compact flat slicing with \(q(t)=a(t)^2 I\). The spacetime expands for \(c<0\) and contracts for \(c>0\). In either case \(H^2=\Lambda/3\).

## What the full equations say along the curve

The canonical momentum is \(\pi=c\,dV\). For arbitrary spatial lapse \(N\), the original classical Hamiltonian evaluated at this momentum satisfies
\[
 \mathcal H_N(q,\phi,c\,dV)=U_N(q,\phi).
\]
Here \(U_N\) excludes the cosmological term. The equality holds at every configuration. On the displayed curve the right side vanishes for all \(N\), as does the spatial constraint for every vector field. Every higher phase coefficient and its momentum vanish individually there.

At unit lapse the right side is also stationary there **against all field tests**. Differentiating the identity and using symmetry of \(d^2 V\) proves the second Hamilton equation. The first follows from \(2A_1\pi=-(c/2)(q,0)\). [HJFlowGraph](HJFlowGraph.lean) and [HJHamilton](HJHamilton.lean) prove the Hamiltonian partial derivatives. [HJOrbit](HJOrbit.lean) proves both equations along the actual curve, with configuration derivatives tested by all integrated functionals and momentum derivatives by all fixed field variations. The quantifiers do not assert that inhomogeneous changes of lapse keep the curve homogeneous.

The clock has an offset fixed by \(a(0)=1\) and reads
\[
       \tau_c(q)=\frac{1}{3H}\log\!\left(\frac{V(q)}{V(I)}\right).
\]
It gives \(t\) exactly on the unit-lapse curve. For any relabeling of the points, evaluating the same functional gives the original reading at the corresponding point. The result assumes the branch and the homogeneous slicing. It does not identify an absolute origin, or make total volume a Dirac observable for arbitrary refoliations.

## A finite dilation test

For \(R_s(q,\phi)=(e^s q,\phi)\), [HJHomogeneous](HJHomogeneous.lean) integrates the infinitesimal dilation identity, including the first two variations. Write \(F_n\) for the [wave coefficients](HJ-Frequency.md). With \(c'=ce^{3s/2}\) and \(z_0=(I,0)\), [HJScaleWave](HJScaleWave.lean) proves
\[
   \frac{F_n(c,R_s z)}{F_0(c,R_s z_0)}
            = e^{2sn} F_n(c',z)
\]
for the full coefficient function. The denominator is a constant phase for fixed \(s,c\). For the two tensor polarizations at \(s=2\log a\), the frequency ratio in the Hessian test becomes \(z^2=16k^2/(a^2 c^2)\) at physical gradient coefficient one. [HJScaleTest](HJScaleTest.lean) proves that every finite \(a\) has offending high frequencies. For a unit polarization and \(|z|<1\) the sum of the positive-order second variations is
\[
         i\frac{ca^3}{8}\frac{z^2\cos z}{\cos z+z\sin z}.
\]

## The perturbative Hamiltonian

[HJCoMoving](HJCoMoving.lean) differentiates the change of configuration at fixed comoving field. For \(\pi=c\,dV+P\), subtracting the total derivative of \(cV\) in the canonical one-form and following the moving coordinates gives \(\mathcal H_{\rm mov}=\mathcal H-\langle P,\dot q_{\rm drift}\rangle\). This cancels the drift in the [exact momentum shift](HJ-TENSOR-SYMBOL.md). The two-sided limit in a canonical tensor coordinate \(x\) and its momentum \(p\) is
\[
             \mathcal H_2=a^{-3}p^2+\tfrac14ak^2x^2.
\]
This is consistent with the kinetic and gradient terms of [Maldacena, Eqs. (2.27)–(2.28)](https://arxiv.org/pdf/astro-ph/0210603#page=12), with the gravitational coupling and the norm of the real sine polarization kept explicit here. This computation is a restricted quadratic limit in the full symbol. It does not solve the nonlinear constraints for a finite tensor amplitude.
