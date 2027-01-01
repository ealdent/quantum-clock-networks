# Divergence of the normalized Hermite evaluations

Import `SplitHermite` and open `ADM.Split.Hermite`. For any complex \(z\)
and real variance \(V>0\), let \(P_0=1\), \(P_1=z\) and
\(P_{k+2}=zP_{k+1}-(k+1)VP_k\). Write \(w_k=k!V^k\) and
\(a_k=|P_k|^2/w_k\).

The theorem `unbounded z hV C` gives a finite cutoff \(m\) with
\(\sum_{k<m}a_k>C\). The quantitative statement `growth z hV t` proves

\[
 tV\le 4(2V+|z|^2)\sum_{k<2^t+1}a_k.
\]

## A common proof for real and complex arguments

With \(a=P_k\), \(b=P_{k+1}\) and \(r=(k+1)V\), define

\[
 D_k=\operatorname{Re}(za\bar b-zb\bar a),\qquad
 E_k=r|a|^2+|b|^2-\operatorname{Re}(za\bar b).
\]

Inserting the recurrence gives two exact identities,

\[
 D_{k+1}=2(\operatorname{Im} z)^2|b|^2+r D_k,\qquad
 E_{k+1}=r E_k+V|b|^2+r D_k .
\]

Since \(D_0=2(\operatorname{Im} z)^2\) and \(E_0=V\), induction gives
\(D_k\ge0\) and \(E_k\ge Vw_k\). In particular the complex correction
has a favorable sign and vanishes on the real axis. The upper bound
\(E_k\le (r+|z|^2)|a|^2+2|b|^2\) then gives `pair_lower`,

\[
 V\le (k+1)(2V+|z|^2)(a_k+a_{k+1}).
\]

Sum over \(m\le k<2m\) with \(m\ge1\). The coefficient \(k+1\) is at
most \(2m\), so each block contributes a fixed positive amount to the
sum of consecutive pairs. Adding the first \(t\) such blocks and counting
each term at most twice yields the stated bound. This uses only finite
sums and holds at every complex parameter, including zero. Applying it
to an operator requires a separate argument identifying the corresponding
Gram norms and coefficients.
