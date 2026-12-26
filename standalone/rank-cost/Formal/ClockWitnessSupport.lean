import Formal.ClockWitnessTotal

/-!
Success on all trials rules out any weight in the uniformly
labeled complement when there are at least two readings.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Witness
open Readout Resonance Register

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

variable (A B : Family (ZMod d) X) (u : X × X → ℂ)

theorem nested : common A B u ≤ selected A B u := by
  rw [common,weight,selected,weight,Fintype.sum_prod_type]
  refine sum_le_sum fun i _ => ?_
  exact single_le_sum (f:=fun j => Complex.normSq ((grid A B).coefficients u (i,j)))
    (fun _ _ => Complex.normSq_nonneg _) (mem_univ i)

theorem selected_bound : selected A B u ≤ weight u := (grid A B).bessel _

theorem common_bound : common A B u ≤ weight u := (togetherFamily A B).bessel _

theorem loss_estimate :
    ((d:ℝ)-1)*(weight u-common A B u) ≤ d*(weight u-agreement A B u) := by
  rw [table]
  have k : (d:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  rw [mul_sub (d:ℝ),mul_add,mul_div_cancel₀ _ k]
  linarith only [nested A B u]

theorem no_gain : agreement A B u ≤ weight u := by
  have k : 1 ≤ (d:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have h := mul_nonneg (sub_nonneg.mpr k) (sub_nonneg.mpr (common_bound A B u))
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (h.trans (loss_estimate A B u)) (by positivity))

theorem along (hd : 1 < d) :
    agreement A B u = weight u ↔ common A B u = weight u := by
  constructor
  · intro h
    have e := loss_estimate A B u
    rw [h,sub_self,mul_zero] at e
    have p : 0 < (d:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hd)
    exact le_antisymm (common_bound A B u)
      (sub_nonpos.mp (nonpos_of_mul_nonpos_right e p))
  intro h
  have b := le_antisymm (selected_bound A B u) (h ▸ nested A B u)
  rw [table,h,b,sub_self,zero_div,add_zero]

theorem support (hd : 1 < d) :
    agreement A B u = weight u ↔
      u = expand (togetherFamily A B).vec ((togetherFamily A B).coefficients u) := by
  have k := (togetherFamily A B).split u u
  rw [dot_self,dot_self,dot_self,← Complex.ofReal_sub,Complex.ofReal_inj] at k
  rw [along _ _ _ hd,common,← sub_eq_zero,← neg_eq_zero,neg_sub,← k,
    Selection.weight_zero]
  exact sub_eq_zero

end ClockNetwork.Witness
