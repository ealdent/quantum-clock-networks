# A signed endpoint test from two convolutions

`ADM.Slice.Signed.conv x y n` is the coefficient of degree \(n\) in the formal product. All four sequences \(A,x,y,z\) are real and may change sign.

Let \(m_n,j_n>0\), \(m_i m_k\le m_{i+k}\), and
\(c(n+1)m_n\le j_n\le C(n+1)m_n\) with \(c>0\).
Suppose \(j_{n-k}/j_n\to1\) for each fixed \(k\). Given \(\sum A_k=S\) and \(|A_k|\le u_k m_k\) with \(u\) summable, `convolution_limit` gives
\[
\frac{(A*j)_n}{j_n}\longrightarrow S .
\]
Indeed each summand has absolute value at most \((C/c)u_k\). The proof applies `triangular_limit`, which controls the tail beyond a fixed head using a summable majorant on the triangular rows alone.

For \(|x_n|\le Bm_n\), `convolution_bound` gives
\[
\left|\frac{(x*y)_n}{j_n}\right|
 \le \frac{B}{c(n+1)}\sum_{k=0}^n \frac{|y_k|}{m_k}.
\]
Thus `convolution_zero` applies if \(|y_n|/m_n\to0\). The same limit for \(|z_n|/m_n\) supplies a uniform bound on this ratio and handles \(z*z\).

`determinant_asymptotic` proves
\[
\frac{(A*j)_n-((x*y)_n-(z*z)_n)}{j_n}\longrightarrow S .
\]
In particular a residual \(o(j_n)\) forces \(S=0\). `determinant_limit` gives this conclusion directly for an exact coefficient identity. The application to tilted geometries must supply the sequence estimates and coefficient identity separately.

Checked with Lean using `-j2 --trust=0 -DwarningAsError=true`. All six theorem audits report only `propext`, `Classical.choice` and `Quot.sound`.
