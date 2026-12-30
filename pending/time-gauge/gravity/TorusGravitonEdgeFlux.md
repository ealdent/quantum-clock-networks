# Tapered pair moments and their boundary terms

The module `TorusGravitonEdgeFlux` imports only `TorusGravitonEdgeBase`.
All seven public results belong to `ADM.Quantum.Osgood.Pair.Edge`.

Write \(w_j=(L-j)_+/L\), \(q_j=(j+1)/L\),
\(M_d(X)=\sum_{j<L}w_j X_{j,j+d}\), \(A=A(k,t)\), \(B=B(k,t)\), and
\(D X=\mathrm{rhs}(k,t,X)\). For \(L>0\), summation by parts gives

\[
\sum_{j<L}w_j\big((j+1)F_{j+1}-jF_j\big)
=\sum_{j<L}q_j F_{j+1}.
\]

The telescoping terms are \(G_{j+1}-G_j\) with \(G_j=j\,w_j F_j\).
Here \(G_0=G_L=0\). For the diagonal use
\(F_{j+1}=X_{j+1,j}-X_{j,j+1}\). For the next band use
\(F_{j+1}=X_{j+1,j+1}-X_{j,j+2}\).
The two identities `moment_rhs_zero` and `moment_rhs_one` are

\[
\begin{aligned}
M_0(DX)&=iB\sum_{j<L}q_j (X_{j+1,j}-X_{j,j+1}),\\
M_1(DX)&=i\left[-2AM_1(X)+B\left(
-M_0(X)+\sum_{j<L}q_j X_{j+1,j+1}
-M_2(X)-\sum_{j<L}q_j X_{j,j+2}\right)\right].
\end{aligned}
\]

The identities hold for arbitrary complex tables and include the empty sums at \(L=0\).

## Error bounds

For \(L>0\) set \(p_j=\operatorname{Re}X_{j,j}\) and
\(e=1-\operatorname{Re}M_0(X)\). Assume
\(\sum_{j<L+2}p_j\le1\) and \(|X_{n,m}|\le(p_n+p_m)/2\) for all \(n,m\).
Taking \(m=n\) gives \(|X_{n,n}|\le p_n\), so \(X_{n,n}=p_n\ge0\).
Subtracting the tapered mass from the finite mass bound gives
`flux_deficit` and its expansion `flux_tail_le`,

\[
\sum_{j<L+2}(1-w_j)p_j=\sum_{j<L}(j/L)p_j+p_L+p_{L+1}\le e.
\]

For \(0\le d\le2\) and \(j<L\), monotonicity gives
\(q_j\le 1-w_{j+d}+1/L\). The shifted indices are distinct and below \(L+2\).
Thus \(\sum_{j<L}q_j p_{j+d}\le e+1/L\).
Averaging over the two indices gives the same bound on
\(\big|\sum_{j<L}q_j X_{j+a,j+b}\big|\) for \(0\le a,b\le2\).

`norm_moment_rhs_zero` and `norm_moment_rhs_one` use the common constant \(3\),

\[
\begin{aligned}
|M_0(DX)| &\le 3|B|(e+1/L),\\
|M_1(DX)+i(2AM_1(X)+B(1+M_2(X)))| &\le 3|B|(e+1/L).
\end{aligned}
\]

The first inequality uses two weighted sums. The second uses two weighted sums
and \(|1-M_0(X)|=e\). The \(A\) term cancels exactly.

## Derivatives

`moment_residual L d k t ε R h` works for every \(L,d\).
Set \(X(s)_{n,m}=R(n,m,s)\). At a fixed time \(t\), assume each entry
\(R(j,j+d,\cdot)\) with \(j<L\) has a derivative \(z_j\) within \(\varepsilon\)
of \((D X(t))_{j,j+d}\). Then \(M_d(X(\cdot))\) has a derivative \(z\) at \(t\)
with \(|z-M_d(DX(t))|\le L\varepsilon\).
This follows by finite differentiation and \(0\le w_j\le1\).
It requires no mass bound or hypotheses on other derivatives.
