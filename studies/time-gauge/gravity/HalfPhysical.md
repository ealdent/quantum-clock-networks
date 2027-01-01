# The physical quotient and the Gaussian completion

In `ADM.Quantum.HalfFock` write \(P\) for the complex cylinder polynomials and \(X_f(h)=I[fh]\) for a field, with normalized spatial average \(I\). Take the normal equations on the polynomial domain to mean annihilation of every \(X_f p\). All smooth real profiles are allowed. Take the spatial equations to mean annihilation of every \(D_Xp\).

## Algebraic solution

[HalfPhysicalDual.lean](HalfPhysicalDual.lean) defines \(\delta(p)=p(0)\) as `origin`. Evaluation kills \(X_fp\), and the derivation \(D_X\) has zero vector field at the origin. Thus \(\delta\) solves both equations. Polynomial induction gives
\[
 \ell(X_f p)=0\ \text{for all }f,p\quad\Longrightarrow\quad
 \ell=\ell(1)\delta
\]
for every complex linear functional \(\ell\), with no continuity assumed. The theorems are `solution_eq`, `normalized_unique` and `joint_iff`.

[HalfPhysical.lean](HalfPhysical.lean) proves
\[
 \operatorname{span}_{\mathbb C}\{X_f p\}=\ker\delta,\qquad
 P/\ker\delta\simeq\mathbb C,\qquad
 G(p,q)=\overline{\delta(p)}\,\delta(q).
\]
All spatial images already belong to this span. The displayed positive form is the unique normalized Hermitian form annihilating the normal images in the second slot. Its null space is \(\ker\delta\). The quotient has the ordinary complex line norm. This is a solution for the cylinder algebra and its specified constraints. A statement about a larger test algebra requires a map to this representation and a separate argument concerning its kernel.

## One field suffices for the Hilbert obstruction

Use the Gaussian completion `Space` from [HalfFock.lean](HalfFock.lean), with dense embedding \(J\) and inner product given by the Gaussian moments. [HalfPhysicalDense.lean](HalfPhysicalDense.lean) proves the stronger one-field statement
\[
 \overline{J(X_fP)}=\mathrm{Space}\quad(f\ne0).
\]
Consequently any vector \(v\) satisfying \(\langle v,J(X_f p)\rangle=0\) for every polynomial \(p\) at even one nonzero \(f\) is zero. This is a weak equation on tests and requires no self-adjoint extension. Use `dense_field` and `weak_zero`, or `no_weak_joint` for all fields.

The proof first normalizes \(f\) so \(I[f^2]=1\). Set \(D=d_f\), \(T=X_f-D\). Stein's identity gives \(T^*=D\) in the polynomial pairing, and \(DT=1+TD\). Decompose an arbitrary polynomial as \(p=r+X_fs\) with \(Dr=0\) by subtracting the component of each linear generator along \(f\).

[HalfPhysicalHermite.lean](HalfPhysicalHermite.lean) starts with \(E_0=r\) and uses
\[
 E_{n+1}=-\frac{T^2E_n}{2n+1},\qquad DT E_n=(2n+1)E_n .
\]
The vectors are pairwise orthogonal and \(E_n-r\in X_fP\). Their squared norms obey
\[
 (2n+1)\|JE_{n+1}\|^2=(2n+2)\|JE_n\|^2 .
\]
[HalfPhysicalBound.lean](HalfPhysicalBound.lean) bounds \(\|JE_n\|^4\le(4n+1)\|Jr\|^4\). Averaging \(E_0,\ldots,E_{n-1}\) and using orthogonality gives a polynomial \(q_n\) with
\[
 n\,\|Jr-J(X_f q_n)\|^4\le4\|Jr\|^4\qquad(n\ge1).
\]
The transverse factor stays inside the calculation, so this argument never multiplies a Hilbert limit by an unbounded operator.

## Where continuity fails

The algebraic kernel is dense in the kinematical Hilbert norm. In fact `origin_graph_dense` proves that the closure of \(\{(Jp,\delta(p)):p\in P\}\) is the entire \(\mathrm{Space}\times\mathbb C\). Thus evaluation has no continuous extension and its graph is not closable as a single-valued operator. `origin_unbounded` produces tests of value one and arbitrarily small kinematical norm. The rank-one physical form therefore gives a different topology. No group averaging or measure on smooth fields is assumed.
