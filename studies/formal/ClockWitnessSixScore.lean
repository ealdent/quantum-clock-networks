import Formal.ClockWitnessAttain

/-!
At six ticks the optimal three-way score is three quarters.
The construction gives pair agreement 127/162 and has seven
excitations distributed over the fifteen physical rings.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Witness
open Readout Resonance Register

variable {d : ℕ} [NeZero d]

theorem first_accuracy :
    accuracy d 0 = (∑ q : ZMod d, ((count q:ℝ))^2) /
      (d * ∑ q : ZMod d, (count q:ℝ)) := by
  have k (i : ZMod d) : (capacity i)⁻¹ * capacity i ^ 2 = capacity i := by
    have h := (cap_pos i).ne'
    field_simp
  rw [agreement_formula,size,resource,lengthSq]
  simp only [price,zero_mul,add_zero,inv_inv,k]
  simp only [capacity,div_pow,← sum_div]
  have g : (d:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  field_simp

theorem six_agreement : accuracy 6 0 = 127/162 := by
  rw [first_accuracy]
  simp only [count]
  rw [index_sum (d:=6) (fun k => ((max k (6-k):ℕ):ℝ)^2),
    index_sum (d:=6) (fun k => ((max k (6-k):ℕ):ℝ))]
  norm_num [sum_range_succ]

section
local instance : Fact (2 < (6:ℕ)) := ⟨by decide⟩
set_option synthInstance.maxSize 1024

theorem six_realizes :
    ∃ u, weight u = 1 ∧ Eigen (freeThree (ringOp 6 4) 6) (15 + 7 * spacing 6) u ∧
      success (left sixBanks 6) (right sixBanks 6) u = 127/162 ∧
      three (left sixBanks 6) (right sixBanks 6) (third sixBanks 6) u = 3/4 := by
  have h := three_banks sixBanks 6 (le_refl (0:ℝ))
  rw [six_agreement,optimal_score (le_refl (0:ℝ)),zero_mul,add_zero,mul_one,
    even_ticks (by decide : Even 6)] at h
  have k : Register.total 6 (spacing 6) + level (spacing 6) (center 6) = 15 + 7 * spacing 6 := by
    rw [Register.total,level,center_val]
    norm_num [middle];ring
  rwa [k] at h
end

end ClockNetwork.Witness
