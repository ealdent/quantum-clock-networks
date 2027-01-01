# Spatial covariance annihilates symmetric two-index labels

On the smooth three-torus let \(T_{ij}(f)=T_{ji}(f)\) be real-linear in
the test function, with Lie response

\[
 R_X T_{ij}(f)=T_{ij}\!\left(X\cdot\partial f+
 w\,(\operatorname{div}X)f\right)+
 \sum_k\left(T_{kj}(f\,\partial_kX^i)+T_{ik}(f\,\partial_kX^j)\right).
\]

Here \(w\) is the **external test weight**. For instance a contravariant
two-index coefficient of intrinsic density weight \(-1/2\) has external
weight \(3/2\) after integration by parts. This example motivates the
choice of signs. The theorem covers every real \(w\).

## Result and assumptions

In the namespace ADM.Quantum.TensorWard, Ward.zero states that every
real bilinear pairing \(B\) of these labels satisfying
\(B(R_Xt,s)+B(t,R_Xs)=0\) vanishes identically. It needs index symmetry
in the first argument only. It does not require exchange symmetry of
the two arguments, positivity, continuity, locality or a distributional
kernel.

For a complex linear realization \(J\) into an inner product space, the
theorem vanish uses \(D_XT=iR_XT\) and symmetry of \(D_X\) between the
displayed labels. The real part of the target inner product satisfies
the bilinear identity, so each vector \(JT_{ij}(f)\) has zero norm and
hence vanishes. The variant vanish_mod only requires
\(JD_XT=iJR_XT\). Neither variant assumes a normal operator, symmetry
of normal operators, an invariant seed, injectivity of \(J\), or a
Hilbert completion.

The concrete ADM application must separately establish that the relevant
labels exist in the chosen test domain and transform with this response.
The theorem excludes surviving tensor labels there. By itself it does
not show that a scalar transition or the state producing the labels
must vanish.

## Proof

1. Restrict the shift to \(h(x_k)\partial_k\), keeping arbitrary smooth
   functions of **all** coordinates as test coefficients. The effective
   weight in component \(ij\) is \(a=w+\delta_{ik}+\delta_{jk}\). Write
   \(P_a(h)=h\partial_k+a h'\).
2. TensorWardAxis proves the exact multiplication identity
   \[
    \{P_a(h),P_a(g)\}-\{P_a(1),P_a(hg)\}
       =2a(a-1)M_{h'g'}.
   \]
   For a pairing between weights \(a,b\), moving both generators across
   the pairing reverses their order. TensorWardMixed sums the sine and
   cosine cases to obtain
   \((a-b)(a+b-1)B(f,g)=0\).
3. At equal weights \(a=b\) outside \(0,1/2,1\), multiplication by
   \(m=h'g'\) is symmetric. Skew symmetry of the shifts with amplitudes
   \(m\) and \(1\) then gives \((2a-1)B(m'f,g)=0\). The two choices
   \(m=\cos^2 x_k\) and \(m=-\cos x_k\sin x_k\) have derivatives whose
   squares sum to one. Thus \(B=0\) for arbitrary coefficients.
4. Pair a diagonal label \(ii\) with any \(mn\). For \(w\ge0\), choose
   axis \(i\). The first weight is at least two, the second nonnegative.
   For \(w<0\), choose an axis different from \(i,m\), possible in
   dimension three. The first weight is negative, the second less than
   one. In either case the first weight avoids the three exceptions and
   the weights cannot sum to one. Steps 2 and 3 kill this entire row.
5. Shearing the zero row \(ii\) with \(h(x_j)\partial_i\) now forces the
   pairing against \(2T_{ij}(fh')\) to vanish. Choosing the sine and
   cosine recovers arbitrary \(T_{ij}(f)\).

The import order is TensorWardAxis, TensorWardMixed, TensorWardForm,
then TensorWard. The entry point is
`vanish w T D J ha hc hs hd hr i j f`, where the hypotheses are
additivity, real scaling, index symmetry, spatial symmetry and the
response formula above.
