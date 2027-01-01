# The graph defect survives every fixed smooth directional derivative

Take $s_k(x)=\sin(kx^0)$ and $P_k = V[a s_k]V[s_k]$, where $V[f]$ denotes lapse-smeared volume. For any finite ordered list $w$ of fixed smooth metric and scalar variations, including the empty list, Lean proves

$$
D_w P_k(z)\longrightarrow 0,
\qquad
D_w(H_N P_k)(z)\longrightarrow D_w\bigl(\tfrac38 V[Na]\bigr)(z).
$$

The same sequence works for every such list, every smooth admissible configuration $z$, every lapse $N$, scalar interaction and cosmological constant. Choosing $a=N\ne 0$ gives a limit whose zeroth component is strictly positive everywhere. Thus adding these derivative tests in both the input and output does not restore uniqueness of the limiting normal action.

[HJDirectional.lean](HJDirectional.lean) identifies the wave-valued derivative with the ordinary derivative along the existing configuration line. Metric variations use that line’s symmetric projection. The head of a list is its outermost derivative. `iterated_deriv` supplies the actual `HasDerivAt` statement at every stage.

[HJJetLimits.lean](HJJetLimits.lean) treats products of local integrals with bounded weakly convergent spatial weights. A fixed configuration derivative replaces the local density by its variation and leaves the spatial weight unchanged. The product rule preserves this property through all finite orders.

[HJJetProbe.lean](HJJetProbe.lean) applies that argument to both sides of the graph. The kinetic term on $P_k$ is $3V[N a s_k^2]/4$, while the potential multiplies $P_k$. The weak spatial means are zero for $s_k$ and one half for $s_k^2$.

[HJJetHilbert.lean](HJJetHilbert.lean) proves the same limits in sampled $L^2$ for each fixed derivative under the full-polynomial integrability assumption of `Sampling`. Derivatives are taken on polynomial waves before passing to almost-everywhere classes. There is no assertion of uniformity over directions or derivative orders, convergence in a norm controlling a full Hessian kernel, or a derivative operator defined directly on the quotient.
