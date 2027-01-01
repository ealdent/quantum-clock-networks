# Operator brackets on functions of a metric

[MetricOperators.lean](MetricOperators.lean) and [MetricCommutators.lean](MetricCommutators.lean) use the namespace `Wheeler.Calculus`. Their common domain is `Domain.Wave C.value`, a complex vector subspace of functions on the configuration space. Its elements are complex combinations of finite sums of products of integrated local observables. Equality is equality of functions at every configuration. The choice of polynomial that presents a function has no effect on either operator.

Write $p_a$ for the first variation of an observable $a$ at $q$, and $B_a(v)$ for its Hessian applied to a velocity. All formulas below are evaluated at arbitrary $q$. A normal generator has potential $U_n$, symbol $A_n$, and local product $N_n(a,b)$ whose value is $\langle p_a,A_n p_b\rangle$. A shift has vector $X$ and local change $S_X(a)$ with value $\langle p_a,X\rangle$. The two records encode first variations through

$$
\begin{aligned}
\langle p_{N_n(a,b)},v\rangle &=
 dA_n[v](p_a,p_b)+\langle B_a(v),A_n p_b\rangle+\langle B_b(v),A_n p_a\rangle,\\
\langle p_{S_X(a)},v\rangle &=
 \langle B_a(v),X\rangle+\langle p_a,dX[v]\rangle.
\end{aligned}
$$

These equations specify only the tested derivatives. The construction does not impose bracket relations on either record. With $\hbar=1$, `H loc n` is $H_n=-K_n+U_n$ and `D s` is $D_X=-i\delta_X$. The locality input `loc : C.Locality` justifies using only the mixed part of the second variation for $K_n$. The shift needs no locality input.

## Necessary and sufficient conditions

The three iff theorems compare endomorphisms of the same complex domain. The following identities are tested on every choice of local observables $a,b,c$. No spanning hypothesis on their momenta is required.

* `HH_iff loc n m s` gives $[H_n,H_m]=iD_X$ exactly when
  $2(\langle p_{U_n},A_m p_a\rangle - \langle p_{U_m},A_n p_a\rangle)=\langle p_a,X\rangle$
  and the cyclic sum $\sum_{\mathrm{cyc}}dA_n[A_m p_a](p_b,p_c)$ is unchanged on interchanging $n,m$. By Hessian symmetry, the six Hessian terms in each order cancel those in the opposite order. Symmetry of the tested $dA_n$ follows by differentiating an equality of functions throughout configuration space. This is why the cyclic test is valid here.
* `DH_iff loc s n h` gives $[D_X,H_n]=iH_h$ exactly when $\langle p_{U_n},X\rangle=-U_h$ and
  $dA_n[X](p_a,p_b)-\langle p_a,dX[A_n p_b]\rangle-\langle p_b,dX[A_n p_a]\rangle=-\langle p_a,A_h p_b\rangle$.
* `DD_iff x y z` gives $[D_X,D_Y]=iD_Z$ exactly when $\langle p_a,dX[Y]-dY[X]\rangle=\langle p_a,Z\rangle$. If these momenta separate velocities, the tested equality implies equality of vectors.

For direct use, `HH loc n m s hkin hcross` accepts termwise interchange in the cyclic identity and the potential identity. `DH loc s n h hkin hpot` takes the two transport rules. `DD x y z he` accepts the vector equality $dX[Y]-dY[X]=Z$. All three allow field-dependent shifts.

The results concern one stated prescription for removing same-factor contact terms. Each concrete geometry must still supply the local language, the calculus and locality witnesses, the variations and the bracket tests. These proofs do not construct a regulator limit, a Hilbert-space inner product, self-adjoint extensions or a physical solution space.
