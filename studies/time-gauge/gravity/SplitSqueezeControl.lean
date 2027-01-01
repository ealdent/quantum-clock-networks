import SplitSqueezeBounds
import SplitFlatKin

/-! # The kinetic cost cannot be hidden by cancellation against curvature -/
noncomputable section
namespace ADM.Split.Squeeze
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Repeat FlatPair
variable {n : ℕ}
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A

/-- Even destructive interference must leave the separated part visible. -/
theorem kinetic_estimate (n : ℕ) (d r : ℝ) (c : ℂ) :
    kineticCost n d r ≤ ‖Finite.embed (state n d r - c • (1:Repeat.State))‖ +
      ‖Finite.embed (value n d potential)‖ := by
  have h := kinetic_lower_weighted n d ((r:ℂ)^2) c
  rw [norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,←mul_assoc] at h
  refine h.trans ?_
  have e : (r:ℂ)^2 • value n d kinetic - c • (1:Repeat.State) =
      state n d r - c • (1:Repeat.State) - value n d potential := by
    rw [split]
    abel
  rw [e,map_sub]
  exact norm_sub_le _ _

theorem control_small : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 20 ≤ n →
    ∀ (d r : ℝ) (c : ℂ), d^2 * count n ≤ 1 →
    cost n d + kineticCost n d r ≤ C * ‖Finite.embed (state n d r - c • (1:Repeat.State))‖ := by
  obtain ⟨_,B,h⟩ := bounds
  have hp := prefactor_pos
  refine ⟨1 + (1 + |B|) * prefactor⁻¹,by positivity,?_⟩
  intro n hn d r c hd
  let p := ‖Finite.embed (state n d r - c • (1:Repeat.State))‖
  have hq : cost n d ≤ prefactor⁻¹ * p := (le_inv_mul_iff₀ hp).mpr (lower hn d r c)
  have hv := (h n d r hd).2.trans
    (mul_le_mul_of_nonneg_right (le_abs_self B) (cost_nonneg n d))

  calc
    _ ≤ cost n d + (p + |B| * cost n d) :=
      add_le_add le_rfl ((kinetic_estimate _ _ _ _).trans (add_le_add le_rfl hv))
    _ = p + (1 + |B|) * cost n d := by ring
    _ ≤ p + (1 + |B|) * (prefactor⁻¹ * p) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hq (by positivity))
    _ = (1 + (1 + |B|) * prefactor⁻¹) * p := by ring

theorem contract_width (n : ℕ) (d : ℝ) :
    ∃ t : ℝ, 0 < t ∧ |t| ≤ 1 ∧ (t*d)^2 * count n ≤ 1 := by
  have h := count_pos n
  let a := |d| * Real.sqrt (count n)
  have ha : 0 ≤ a := by unfold a; positivity
  let t := (1+a)⁻¹
  have ht : 0 < t := by unfold t; positivity
  have hb : (1+a) * t = 1 := mul_inv_cancel₀ (by positivity)
  have hc : (t*a)^2 ≤ 1 := pow_le_one₀ (by positivity) (by nlinarith)
  refine ⟨t,ht,by rw [abs_of_pos ht]; nlinarith,?_⟩
  rw [mul_pow,mul_pow,sq_abs,Real.sq_sqrt h.le] at hc
  rw [mul_pow,mul_assoc]
  exact hc

#print axioms kinetic_estimate
#print axioms control_small
#print axioms contract_width

end ADM.Split.Squeeze
