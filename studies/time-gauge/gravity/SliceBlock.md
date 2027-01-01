# Block dilation for the reduced readings

Import `SliceBlock`. The namespace is `ADM.Slice.Block`. The only Hilbert-space assumptions are completeness over the complex numbers. \(E\) is physical and \(F\) is auxiliary.

`Full E F` is the Hilbert direct sum. Write
\[
 Jv=(v,0),\qquad T_d(v,u)=(v,U_du),\qquad
 A(G,B)=\begin{pmatrix}G&B^\dagger\\B&0\end{pmatrix}.
\]
For an isometric action \(U\) without simultaneous fixed vectors except zero, `fixed` identifies the fixed subspace of \(T\) with exactly \(JE\). `T_zero`, `T_add`, `T_continuous` inherit the corresponding properties separately. The addition law uses \((U_d).\mathrm{comp}(U_x)\).

For \(G\) self-adjoint, `self` proves self-adjointness. `compression` gives \(J^\dagger A(G,B)J=G\). `bound_sharp`, `difference`, `A_continuous`, `A_strong` give the bound \(\|A(G,B)\|\le\|G\|+\|B\|\), the same bound for differences and continuity when both inputs vary continuously in operator norm. If \(U_d B_x v=B_{d+x}v\), `covariant G hb d x v` gives full intertwining and `moves G hb` gives covariance on physical inputs. They only need that \(U_d\) preserves inner products.

## What cancels

`product`, `variance`, `excess`, `excess_sq` identify both the ordered correction and the cost on each vector,
\[
 J^\dagger A(G,B) A(H,C) J=GH+B^\dagger C,\qquad
 \|A(G,B)Jv\|^2=\|Gv\|^2+\|Bv\|^2.
\]
The excess vector has norm \(\|Bv\|\). By `comm_iff`, the compressed commutator vanishes exactly when
\[
 \langle Bv,Cw\rangle-\langle Cv,Bw\rangle=-\langle v,[G,H]w\rangle
\]
for all \(v,w\). Use `comm_zero` for the implication from this identity. `size` then gives \(\|[G,H]\|\le2\|B\|\|C\|\).

## What remains

For \(K=[A(G,B),A(H,C)]\), `comm_sq` proves
\[
 \|KJv\|^2=\|J^\dagger KJv\|^2+\|BHv-CGv\|^2 .
\]
For a covariant family \(C_y\), `full_price` shows any bound on the left uniform in \(y\) is at least \(\|BHv\|^2+\|C_xGv\|^2\) for every \(x\). The proof puts zero in the closed convex hull of the auxiliary translate orbit. No integration or regularity of the action is required.

At equal time, `equal_time` gives a translate with squared norm above every threshold strictly below \(2\|B_xGv\|^2\). Thus `equal_time_forces` shows full commutation with all translates requires \(B_xG=0\), even if every compressed bracket vanishes. This criterion is necessary. The general construction does not assert such commutation, or exhibit a particular auxiliary kernel.

The five modules compile in the order `SliceBlockBase`, `SliceBlockOperator`, `SliceBlockCovariance`, `SliceBlockProducts`, `SliceBlock`. All include axiom checks.
