# Heisenberg evolution of a traveling pair

Take an active site i of the finite quadratic Hamiltonian, either sign b, count cutoff N, nonzero branch constant c, and signed gain k. The ambient states evolve by the actual cutoff propagator from time zero. Let X be the matrix element of the annihilator of sign b between the evolved inputs x,y, and Y the corresponding creator at opposite sign. Thus Y is the conjugate of X with inputs swapped and sign flipped. The other occupations, including spectators, may be entangled.

With the real coefficients A,B and boundary defects Z,Z′ from the cutoff commutators, the two derivatives are

$$
X'=-i(AX+BY)+iZ,\qquad Y'=i(AY+BX)-i\overline{Z'}.
$$

Write $D=q-ip$ and $J=q+ip$ for the exact de Sitter mode combinations at k. The derivative of $DX-JY$ is exactly $i(DZ+J\overline{Z'})$. Its initial value is $2X(0)$. The mean-value estimate also applies to the swapped equation. The identity $|D|^2-|J|^2=4$ then recovers both entries. The limiting matrix on the initial column is

$$
\tfrac12\begin{pmatrix}\overline D&J\\\overline J&D\end{pmatrix}.
$$

For any fixed compact time window, `Heisenberg.weighted` bounds the first-row error against the finite-N prediction by
$C |t|\|W_Nx\|\|W_Ny\|/\sqrt{N+1}$ for every $N\ge8$. Here $W_N$ multiplies an occupation by one plus its particle count truncated at N. The constant depends on the window, active system and selected site, independently of the input states, sign and cutoff. This follows from the previously proved weighted moment growth and the two-sided boundary estimate.

For inputs with fixed finite particle caps, even with infinite mode support, the initial ladder action stabilizes exactly. `Heisenberg.cap` and `Heisenberg.uniform` control every pair of bounded inputs with those caps simultaneously. `heisenberg` and `heisenberg_creation` give uniform convergence in time of both matrix elements, using the particle cap of the right input as the fixed initial ladder cutoff.

The argument concerns ambient Fock matrix elements of the truncated quadratic core. It does not assert operator-norm convergence of unbounded ladders, preservation of their full domains by a limiting propagator, or equality with the nonlinear evolution.
