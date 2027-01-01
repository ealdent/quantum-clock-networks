# Extending the radius from a positive endpoint gap

`ADM.Slice.Endpoint.bootstrap` is a finite-sum estimate. Write
\(A_N(x)=\sum_{k<N} f_k x^k\), and likewise \(G_N,H_N\).
Suppose \(f,g\) are nonnegative, \(f_0=0\),
\(g_n=(n+2)(n+1) f_{n+2}\), and the coefficient recurrence is
\(Cg=H+f*g\) with ordinary convolution. For each \(\epsilon>0\)
assume \(H_n\le\epsilon g_n\) eventually. There is no lower bound on
\(H_n\). If \(A_N(R)\le C-\delta\) for all \(N\) and some
\(R,\delta>0\), then \(g_n x^n\) is uniformly bounded for some \(x>R\).

Take \(\epsilon=\delta/4\). On \([R,R+1]\) the finite exceptional head
is bounded by \(K\), so the truncated recurrence gives
\[
  (C-\epsilon-A_N(x))G_N(x)\le K.
\]
Thus \(A_N(x)\le C-2\epsilon\) implies \(G_N(x)\le B=K/\epsilon\).
The inequality \(x^j-R^j\le (x-R)j x^{j-1}\) and the relation for
\(f_{n+2}\) bound **the next truncation** by the current one,
\[
 A_{N+1}(x)-A_{N+1}(R)
 \le (x-R)(f_1+xG_N(x)).
\]
Choose \(x=R+\min\{1,\epsilon/(f_1+(R+1)B+1)\}\).
Induction on \(N\) preserves the gap at this fixed larger radius.
Nonnegativity then bounds each term \(g_n x^n\le G_{n+1}(x)\le B\).

In the tilt application, lower growth at every \(x>R\) contradicts
this conclusion. The theorem isolates the series step. It requires
no analytic continuation or convergence at an unknown radius.
