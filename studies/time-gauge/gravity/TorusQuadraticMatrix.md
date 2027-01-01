# Finite matrix operations with arbitrary spectator states

Import `TorusQuadraticMatrix` and open `ADM.Quantum.Osgood.Quadratic.Encoding`.

Take a finite orthonormal family eᵢ in a complex Hilbert space E. Choose distinct occupations μᵢ supported on a finite set A of signed wave pairs, each with zero net momentum. For any bounded operator B on E, `encode ha hm e B` is the instrument whose active matrix is ⟨eᵢ, B eⱼ⟩. It acts identically on the spectator factor, including all shear slots, and kills inputs whose active occupation is outside the selected family. Theorems `encode_supported`, `encode_star_supported` and `encode_adjoint` give locality in mode support and adjoint compatibility. The state formulas are `encode_ket` for individual code vectors and `encode_row` for arbitrary spectator coordinates.

The bound `encode_norm ha hm hi he B` gives operator norm at most ‖B‖. For each spectator occupation ξ, assemble a vector ∑ⱼ x(μⱼ+ξ) eⱼ. Its squared norm is the slice mass. Apply B and then Bessel's inequality to bound the output slice mass by ‖B‖² times the input mass. The injection (ξ,j) ↦ μⱼ+ξ has disjoint coordinates and covers the whole output. Summation proves the bound on the full neutral Hilbert space, without a product-state or particle-number restriction.

This is a finite compression of B. General products of source operators may traverse unselected intermediate vectors, so multiplicativity on all operators is not asserted.
