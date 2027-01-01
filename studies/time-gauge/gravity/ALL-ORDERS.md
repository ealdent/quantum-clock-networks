# Extending a clock state through the interacting constraints

**What gets proved.** Fix the mixed-Hessian [Einstein–scalar operators](LORENTZIAN.md) on the smooth three-torus. After removing the [three leading factors](Expanding.md), a spatially invariant initial datum in the sectors below that solves the leading local constraints admits corrections to **every finite order**. They solve all the lapse equations together. The resulting formal solution is unique for that datum and sector, modulo the stated specialization. Both a vacuum and an oscillating matter excitation meet the hypotheses. No scalar field has been taken as a monotone internal time.

See [the clock construction and detector](ALL-ORDERS-CLOCK.md) for the actual data, the return to ordinary wave functions and the measurement. The main Lean namespace is `ADM.Quantum.Response.Order.Family`.

## Equation and scale

Use \(16\pi G=\hbar=1\), the normalized integral \(I\), \(v=\sqrt{\det q}\), and
\[
 U(\phi)=\kappa\phi^2/2+b\phi^3/6+d\phi^4/24,\quad
 3c^2/8=2\Lambda,\quad ac=-4,\quad
 \lambda=-3c/8,\quad \kappa=m^2+\lambda^2.
\]
These hypotheses are collected in `Order.Theory`. They force \(c,\lambda\ne0\), \(\Lambda>0\). The algebra permits both branches and real \(m\). Damping and the clock interpretation use \(m>0\). Under the convention that \(H=-c/4\) the expanding branch has \(c<0\).

Write
\[
 F=icI[v]+iaI[vR]-(m+i\lambda)I[v\phi^2]/2,\qquad
 A_N=e^{-F}H[N]e^F,\qquad
 z_t=(e^{4t/3}q,e^{-t}\phi),\quad x=e^{-t/3}.
\]
The notation for conjugation denotes the exact double-commutator action on the polynomial domain. The wave limit justifying this notation is described separately. The proper lapse \(N\) is held fixed. For one evaluation at \(z\), [OrderFreeze](OrderFreeze.lean) permits using the half-density profile \(N\sigma(z)\), with \(\sigma=\sqrt v\). One must freeze it **after** composing operators if there are derivatives acting on the lapse.

For \(\Pi_t p(z)=p(z_t)\), the only powers in \(\Pi_t A_N \Pi_{-t}\) are \(1,x^2,x^3,x^4,x^6\). [OrderFamilyWeights](OrderFamilyWeights.lean) and [OrderFamilyExpansion](OrderFamilyExpansion.lean) derive them from the full Hamiltonian. Curvature, matter gradients, self-interaction and the remaining gravitational derivatives have all been retained. A relative grade \(n\) gains exactly \(x^n\). Volume grows by \(x^{-6}\). The parameter \(t\) labels configurations for this limit. No claim that it is an external time enters the proof.

## The power parameter and the domain

To handle a complex power without differentiating a singular expression at a flat geometry, work with sequences \(p=(p_j)_{j\ge0}\) of actual polynomial waves. A [sector](OrderFamilySector.lean) specifies a subspace, a base grade \(\delta(j)=s+d_0 j\), and a complex exponent \(\alpha\) such that
\[
  i\lambda(s+d_0\alpha)/3=\omega\in\mathbb R .
\]
We keep the shift by \(\omega\) distinct from the quartic coefficient \(d\). The null subspace is the range of \(p_j\mapsto (j-\alpha)p_j\) on the specified subspace. Specialization means quotienting by that range. We prove separately that this operation is respected by evaluation on the regular clock chart. Injectivity of evaluation on the entire quotient is not needed or assumed.

A `Block` of relative grade \(n\) has
\(\Pi_t p_j=x^{\delta(j)+n}p_j\) and a **common finite** scalar spectrum under \(\phi\mapsto e^u\phi\). A `Pure` term has just one scalar degree \(\ell\). A `Piece` is a block satisfying \(D_Xp_j=0\) for every \(j,X\). `Exact` is a finite sum of pieces bounded below in grade. `Small` permits arbitrary blocks above the given lower bound and a null remainder. Both refer to finite expressions. [OrderGeneric](OrderGeneric.lean) extracts the components by differences of translates. Thus taking a coefficient preserves a stable linear subspace, including the subspace on which **every representative** is spatially invariant. [OrderFamilyGap](OrderFamilyGap.lean) proves that a block of strictly lower grade equal to a sum of higher grades modulo null is itself null.

## Why the inverse exists

On a pure term the leading action of the **unit proper lapse** \(A_1\) at grade \(n\), modulo null, is
\[
 K_\phi+\mu_{n\ell},\qquad
 \mu_{n\ell}=m\ell+\omega+i\lambda n/3 .
\]
Here \(K_\phi\) lowers scalar degree by two. [OrderTrace](OrderTrace.lean), [OrderScalar](OrderScalar.lean) and [OrderFamilyLeading](OrderFamilyLeading.lean) obtain this formula by differentiation along the actual configuration curves. The term omitted on passing to the quotient is \(i\lambda d_0(j-\alpha)/3\). Negative scalar degrees vanish by continuity at the zero field. For every \(n>0\) the imaginary part of \(\mu_{n\ell}\) is nonzero. This argument does not invert the grade-zero equation or select the initial datum.

To preserve spatial invariance during inversion, use only polynomials in \(A_1\) and projection onto grades. For a fixed block one can form a finite product
\(\prod_r(1-a_r A_1)\) that sends it at least two grades higher modulo null. For a pure term choose \(a_r=\mu_{n\ell}^{-1}\) to remove its diagonal part, then use the lower scalar degree. Products for a sum commute. This gives both injectivity on grade \(n\) and a preimage via the remaining polynomial when the constant term is removed. [OrderFamilyInvert](OrderFamilyInvert.lean) proves the cancellation and [OrderFamilySolve](OrderFamilySolve.lean) constructs the inverse. Exact spatial invariance is preserved because \([D_X,A_1]=0\) and the dilation commutes with \(D_X\).

## Why one lapse suffices at each step

Suppose the partial state \(p\) satisfies every spatial constraint exactly and every \(A_Np\) is small of order \(n>0\). Take an invariant grade-\(n\) correction \(v\) so \(A_1(p-v)\) has order \(n+1\). Put \(r=p-v\). Then
\[
 A_1 A_N r=A_N A_1 r
\]
because the full bracket is the spatial generator with the actual inverse-metric-dependent shift, which kills \(r\) pointwise. The right side has order \(n+1\), while \(A_N r\) has order \(n\). Injectivity at grade \(n\) raises \(A_N r\) to order \(n+1\), for **every** \(N\). Assuming a fixed shift direction in place of this bracket would lose a step of the proof. [OrderAlgebra](OrderAlgebra.lean), [OrderSpatial](OrderSpatial.lean) and [OrderFamilyLift](OrderFamilyLift.lean) give the identities.

Given initial error of order two, [OrderFamilySeries](OrderFamilySeries.lean) produces one sequence \(p_i\) with \(p_{i+1}-p_i\) of grade \(i+2\) and all errors of order \(i+2\) at \(p_i\). Two such sequences with equal initial data modulo null agree modulo null at every truncation. The theorem also admits distinct initial data, including gravitational Chern–Simons polynomials. [OrderFamilyWords](OrderFamilyWords.lean) propagates the error bound to each fixed nonempty word of the constraints for that same theory. [OrderFamilyRay](OrderFamilyRay.lean) proves that every linear reading killing the null space has a finite rescaled coefficient along the ray.

## Comparison and scope

The need to test integrability in the presence of spatial constraints is familiar from [Giulini and Kiefer](https://arxiv.org/abs/gr-qc/9409014). [Kiefer and Wichmann](https://arxiv.org/abs/1802.01422) organize a Born–Oppenheimer expansion by inverse Planck mass squared and study backreaction and unitarity. The parameter above is an inverse power of volume at fixed rescaled matter. [Chakraborty et al.](https://arxiv.org/pdf/2303.16315#page=16) analyze the large-volume phase, matter weights and Ward identities in asymptotically de Sitter gravity. The inner product, gravitational boundary data, topology and handling of coincident second derivatives require separate comparisons. These precedents give context and no priority claim is intended.

This theorem uses a specified contact subtraction, a restricted spectrum of initial powers and a formal completion. There is no estimate uniform in the truncation order, no summation prescription, no continuum removal of an independent physical regulator, and no global Hilbert norm on the finite-volume kernel.
