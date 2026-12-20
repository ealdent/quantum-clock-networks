import Formal.ClockTickLimitBlocks

/-!
Normalize each active row by the diagonal of the sum. The resulting projectors preserve their own inputs and annihilate every other input.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.TickLimit
open Readout Resonance Register Offset Apparatus Grouped

open Real EnergyShell BinaryStates BinaryPurity Selection Witness
open QuadraticLadder (diagonalMass)
open BinarySign (mat op)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {Z I : Type} [Fintype Z] [Fintype I] {ρ σ : Mat Z} {U : I → Mat Z}
variable {A B : Mat Z} {H F : Z → ℝ} {s t : ℝ} {m d r : ℕ} {i j : I} {x y : Z}
variable {T : Operator Z} {M : I → Operator Z}


theorem absent (h : Readings ρ U) (i : I) (x y : Z) (a : sumState U x x = 0) :
    U i x y = 0 := by
  have p : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
  rw [diagonal h] at a
  have e := (mul_eq_zero.mp a).resolve_left (Nat.cast_ne_zero.mpr p.ne')
  have c := Frozen.cauchy (h.state i) x y
  rw [Frozen.pop,h.populations,e,Complex.zero_re,zero_mul] at c
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (c.antisymm (sq_nonneg _)))

theorem normalize (h : Readings ρ U) (b : sumState U = pinned (sumState U))
    (i : I) : inverse U * (sumState U * U i) = U i := by
  ext x y : 1
  rw [inverse,Matrix.diagonal_mul,b, pinned, Matrix.diagonal_mul,Matrix.diagonal_apply_eq]
  by_cases e : sumState U x x = 0
  · rw [absent h i x y e,mul_zero,mul_zero]
  exact inv_mul_cancel_left₀ e _

theorem fixes (h : Readings ρ U) (g : Apart U) (b : sumState U = pinned (sumState U))
    (i : I) : block U i * U i = U i := by
  rw [block,Matrix.mul_assoc,← (square g i).1,normalize h b]

theorem misses (g : Apart U) (n : i ≠ j) : block U i * U j = 0 := by
  rw [block,Matrix.mul_assoc,g i j n,Matrix.mul_zero]

theorem projects (h : Readings ρ U) (g : Apart U) (b : sumState U = pinned (sumState U))
    (i : I) : block U i * block U i = block U i := by
  conv_rhs => rw [block,commute g b i]
  rw [show block U i = U i * inverse U from commute g b i,← Matrix.mul_assoc]
  exact congrArg (fun M : Mat Z => M * inverse U)
    (by rw [← commute g b i];exact fixes h g b i)

end ClockNetwork.TickLimit
