import SplitEnergyMode

/-! # Summing a normally ordered square over all sites -/
noncomputable section
namespace ADM.SplitWick.Energy
open Grid Wave
open Cube (Frequency Site wave frame point modes scale)
set_option maxHeartbeats 800000
variable {κ : Type} [DecidableEq κ] {n : ℕ} [NeZero n]

private theorem pair_expand (x : Site n) (a : κ × Bool) :
    ((frame n).family κ).W [(x,a),(x,a)] =
      ∑ k ∈ modes n, ∑ l ∈ modes n, ((wave (point x) k:ℂ) * wave (point x) l) •
        prepend scale (k,a) (prepend scale (l,a) 1) := by
  rw [Frame.normal,Frame.normal,Family.W_nil]
  apply Finset.sum_congr rfl
  intro k _
  rw [prepend,Finset.mul_sum,Finset.sum_mul,←Finset.sum_add_distrib,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [mul_smul_comm,smul_mul_assoc,←smul_add,smul_smul]
  rfl

private theorem dual_complex (k l : Frequency) (hk : k ∈ modes n) (hl : l ∈ modes n) :
    (∑ x : Site n, (wave (point x) k:ℂ) * wave (point x) l) =
      if k = l then (n:ℂ)^3 else 0 := by
  have hh := congrArg Complex.ofReal (Cube.dual k l hk hl)
  push_cast at hh
  by_cases h : k = l <;> simpa [h] using hh

theorem parseval (a : κ × Bool) :
    ((n:ℂ)^3)⁻¹ • (∑ x : Site n, ((frame n).family κ).W [(x,a),(x,a)]) =
      ∑ k ∈ modes n, square (k,a) := by
  simp only [pair_expand]
  rw [Finset.sum_comm,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.sum_comm,Finset.sum_eq_single_of_mem k hk,←Finset.sum_smul,
    dual_complex k k hk hk,if_pos rfl,smul_smul,inv_mul_cancel₀ (pow_ne_zero 3 (Nat.cast_ne_zero.mpr (NeZero.ne n))),one_smul]
  · rfl
  intro l hl hlk
  rw [←Finset.sum_smul,dual_complex k l hk hl,if_neg (Ne.symm hlk),zero_smul]

#print axioms parseval
end ADM.SplitWick.Energy
