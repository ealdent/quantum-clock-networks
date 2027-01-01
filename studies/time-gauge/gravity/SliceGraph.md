# Bounded kicks on an unbounded energy domain

`SliceGraphBase` defines `ADM.Slice.Hamiltonian` on a complex Hilbert space. The domain is a dense complex submodule. Symmetry places the graph inside the adjoint graph. The field `maximal` supplies the converse by identifying any candidate pair \((x,y)\) that satisfies \(\langle Hu,x\rangle=\langle u,y\rangle\) on every domain vector \(u\).

`SliceGraph` proves a general identity. Let \(A,B\) be commuting bounded operators. Assume \(A\) preserves the domain and \(HAx=AHx+Bx\) there. `Hamiltonian.power_action` proves that \(A^{n+1}x\) belongs to the domain and
\[
H A^{n+1}x=A^{n+1}Hx+(n+1)A^n Bx.
\]
Pair with a fixed domain vector, move \(H\) to that test vector by symmetry and sum the factorially weighted identity. This only exponentiates bounded operators. Maximality converts the resulting weak equality into `Hamiltonian.exp_action`, giving \(e^Ax\) in the domain and \(He^Ax=e^A(Hx+Bx)\).

For \(HZx=ZHx-iVx\) and \(ZV=VZ\), take \(A=iaZ\), \(B=aV\) with \(a\) real. `Hamiltonian.kick_action` yields
\[
 H e^{iaZ}x=e^{iaZ}(Hx+aVx).
\]
The positive sign follows from \(i(-i)=1\). No domain invariance by \(V\), differentiable unitary evolution, or spectral bound is required. The commutator identity is assumed on the full specified domain. Its extension from a smaller test core would require a separate argument.
