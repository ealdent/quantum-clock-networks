# Kinetic Hessian at a common critical point

[HJHessian.lean](HJHessian.lean) defines \(H_F\) by differentiating
the momentum of the integrated functional \(F\) along a configuration
curve and testing against each fixed smooth field. The pairing
separates momenta. Hence \(H_F\) is independent of the representing
density. It is linear in \(F\), linear in its argument, and symmetric
under the field pairing.

[HJPairHessian.lean](HJPairHessian.lean) uses the local field product
rule to compute the Hessian of
\(P_N(F,G)=\langle p_F,A_N p_G\rangle\). At any configuration with
\(p_F=p_G=0\), for any smooth lapse \(N\),
\[
p_{P_N(F,G)}=0,\qquad
H_{P_N(F,G)}v=H_F(A_N H_Gv)+H_G(A_N H_Fv).
\]
Every term that differentiates the kinetic symbol still contains an
undifferentiated zero momentum. Symmetry of the pairing with \(A_N\)
and of each Hessian converts the two surviving scalar tests into the
displayed field identity.

At the flat metric with zero scalar and \(N=1\), the scalar variation
\(v=(0,f)\) satisfies \(A_1 v=v/2\). If \(H_Fv=\alpha v\) and
\(H_Gv=\beta v\), then \(H_{P_1(F,G)}v=\alpha\beta v\).
This rule holds for every smooth scalar \(f\). Convergence estimates
require separate control of the mode eigenvalues.
