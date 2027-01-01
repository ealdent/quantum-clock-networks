# Gaussian limits of weighted scalar moments

Import `SplitIID` and open `ADM.Split.IID`. Let \(S=\sum_x b_x K_x\) be a finite
sum in a complex algebra. Let \(L\) be a complex linear functional. The
hypotheses in `Row L K b V B` are as follows.

- \(L(1)=1\), and the \(K_x\) commute with one another.
- \(L(K_x)=0\), \(L(K_x^2)=V\), and \(|L(K_x^p)|\le B(p)\).
- For every set \(T\) omitting \(x\) and all natural \(p,q\), write
  \(S_T=\sum_{y\in T} b_y K_y\). Then
  \(L(K_x^p S_T^q)=L(K_x^p)L(S_T^q)\).

The assumptions allow different higher moments at different sites. They
require no norm on the algebra or positivity of the functional.

## Main statements

For any fixed \(k\), `estimate` produces \(C>0\) depending only on
\(k,B,V,D\). Whenever \(D>0\), \(\sum_x |b_x|^2\le D\) and
\(|b_x|\le\delta\le1\) with \(\delta\ge0\), it proves

\[
\big|L(S^k)-G_k(z)\big|\le C\delta,
\qquad z=V\sum_x b_x^2.
\]

The polynomials `gaussian z k` satisfy \(G_0=1\), \(G_1=0\) and
\(G_{k+2}=(k+1)zG_k\). Complex weights enter \(z\) by ordinary squares.
The mass bound uses absolute squares. The theorem `estimate_on` also
applies to a finite subset of an arbitrary index type.

For arrays whose maximum weight tends to zero, `tendsto_moment` gives
convergence to \(G_k(z)\) when the scalar covariance tends to \(z\). The
index set, algebra and functional can vary along any filter. A uniform
mass bound and the row assumptions need hold only eventually. The result
concerns each fixed scalar moment. It gives no uniform estimate in the
order and makes no assertion about convergence of probability measures.

## Proof

For a chosen index \(x\in T\), put \(U=T\setminus\{x\}\). Commutation and
factorization give the exact expansion in `Row.expand`,

\[
 L(K_x^p S_T^q) =
 \sum_{j=0}^{q}\binom qj b_x^j L(K_x^{p+j}) L(S_U^{q-j}).
\]

In `Row.tail_bound`, all terms with \(j\ge r\) together cost at most
\(|b_x|^r M\sum_{j=r}^q\binom qj |B(p+j)|\) if the complementary
moments through order \(q-r\) are bounded by \(M\). For \(p=1\), centering
removes the constant term. Weighting by \(b_x\) and summing over \(x\)
therefore costs at most the square mass times the remaining coefficient.
This proves `bounded` inductively, uniformly over subsets.

For \(p=1\) and \(q=k+1\), the linear term is
\((k+1)b_x V L(S_U^k)\). Restoring the omitted site changes the last moment
by at most a constant times \(|b_x|\), using the same expansion with
\(p=0\) and \(q=k\). This leaves an error bounded by a constant times
\(|b_x|^2\), including the higher terms. Summing with the first weight
produces \(\sum_x |b_x|^3\le D\delta\). Thus `Row.recursion` controls
the error in the Gaussian recurrence. The two-step induction for
`estimate_on` uses \(|z|\le |V|D\) to propagate that error.
