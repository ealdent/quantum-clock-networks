# Pointwise limits do not determine a unique ADM normal

On the given polynomial domain, let $V[f](z)$ denote the normalized integral of $f$ times the positive volume density of configuration $z$. For a fixed smooth smearing $a$, a polynomial wave $p$ and $s_k=\sin(k x^0)$, define

$$
p_k=V[a s_k]V[s_k]p.
$$

For every interaction and cosmological constant and each fixed smooth configuration, Lean proves

$$
p_k(z)\to0,\qquad
(D_Xp_k)(z)\to0,\qquad
(S(N,M)p_k)(z)\to0,\qquad
(H_Np_k)(z)\to \tfrac38 V[Na](z)p(z).
$$

The same sequence works for all lapse and shift tests. In fact the shift limit holds for every first-order shift in the calculus. Taking $a=N$ makes $V[N^2]$ strictly positive at every configuration for any nonzero lapse, even if it changes sign. Taking $p=1$ gives a nowhere-zero limiting polynomial wave.

- [HJWeakModes.lean](HJWeakModes.lean) integrates by parts on the torus to show $s_k$ tends weakly to zero against each smooth smearing while $s_k^2$ tends weakly to $1/2$. The same first limit holds for the momentum tested against any fixed variation.
- [HJProbe.lean](HJProbe.lean) isolates the double commutator and proves that every first-order shift sends these inputs to zero pointwise.
- [HJNonclosable.lean](HJNonclosable.lean) shows that the single commutators vanish in the limit. The double commutator with $V[f],V[h]$ multiplies by $3V[Nfh]/4$. The weak square limit therefore gives the coefficient $3/8$.
- [HJPointwise.lean](HJPointwise.lean) proves that the ADM normal is sequentially closable under pointwise convergence on this domain exactly when the lapse vanishes.

The obstruction concerns the topology of pointwise convergence and this mixed-Hessian prescription. The canonical volume Taylor sequence can have the expected limit while adding $p_k$ to it leaves its pointwise input limit and all shift limits unchanged and changes its normal limit. No conclusion about closability in a Hilbert norm follows.
