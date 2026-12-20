import Formal.ClockTickLimitList

/-!
A lower bound on the sum of off-diagonal overlaps for any schedule. At the threshold a perfectly readable list sums to its pinned diagonal.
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


theorem overlap (h : Readings ρ U) :
    let n := (Fintype.card I:ℝ)
    n*(n*diagonalMass ρ - purity ρ) ≤ cross U := by
  have e := (least (sum_hermitian h)).1
  rw [same h,inner h] at e
  dsimp
  linarith only [e]

theorem no_cross (g : Apart U) : cross U = 0 := by
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  split
  · exact rfl
  next h => rw [g _ _ h,Matrix.trace_zero,Complex.zero_re]

theorem packing (p : 0 < Fintype.card I) (h : Readings ρ U) (g : Apart U) :
    (Fintype.card I:ℝ)*diagonalMass ρ ≤ purity ρ := by
  have b := overlap h
  dsimp only at b
  rw [no_cross g] at b
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right b (Nat.cast_pos.mpr p))

theorem tight (h : Readings ρ U) (g : Apart U)
    (q : purity ρ ≤ (Fintype.card I:ℝ)*diagonalMass ρ) : sumState U = pinned (sumState U) := by
  have e := least (sum_hermitian h)
  apply e.2.mp
  refine e.1.antisymm ?_
  rw [same h,inner h,no_cross g,add_zero,sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left q (Nat.cast_nonneg _)

omit [Fintype I] in
theorem shift_list (h : State ρ) (z : I → Z → ℂ) (e : ∀ i, UnitPhases (z i)) :
    Readings ρ (fun i => rotate (z i) ρ) := by
  refine ⟨fun i => ExchangeRead.rotate_state h (e i),fun i x => ?_,fun i => ?_⟩
  · rw [rotate,mul_right_comm,unit_cancel (e i),one_mul]
  rw [QuadraticLadder.mass (ExchangeRead.rotate_state h (e i)),QuadraticLadder.mass h]
  simp [rotate,show ∀ x, ‖z i x‖ = 1 from e i]

end ClockNetwork.TickLimit
