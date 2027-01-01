import SplitSqueezeBandSize
import SplitSqueezeEighth
import SplitSqueezeKUpper
import SplitSqueezeTen

/-! # Control all density scales without any perturbative condition -/
noncomputable section
namespace ADM.Split.Squeeze.Band
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Repeat FlatPair
variable {n : ℕ}
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A
open Cost
variable {j : ℕ}

theorem kinetic_control : ∃ B : ℝ, 0 < B ∧ ∀ (n : ℕ), 20 ≤ n → ∀ d r : ℝ,
    kineticCost n d r * (1 + density n d^4) ≤ B * ‖Finite.embed (state n d r)‖ := by
  obtain ⟨A,hA,ha⟩ := control
  obtain ⟨C,hC,hc⟩ := ten_bound_all
  refine ⟨A+C,by positivity,?_⟩
  intro n hn d r
  have hl := ha n hn d r 0
  have ht := hc n d r 0
  rw [zero_smul,sub_zero] at hl ht
  rw [add_mul,mul_add,mul_one]
  exact add_le_add ((le_add_of_nonneg_left (cost_nonneg n d)).trans hl) ht

theorem potential_control : ∃ B : ℝ, 0 < B ∧ ∀ (n : ℕ), 20 ≤ n → ∀ d r : ℝ,
    ‖Finite.embed (value n d potential)‖ ≤ B * ‖Finite.embed (state n d r)‖ := by
  obtain ⟨K,hK,hk⟩ := kinetic_upper
  obtain ⟨A,hA,ha⟩ := kinetic_control
  refine ⟨1+K*A,by positivity,?_⟩
  intro n hn d r
  have he : value n d potential = state n d r - (r:ℂ)^2 • value n d kinetic := by
    rw [split,add_sub_cancel_left]
  rw [he,map_sub,add_mul,one_mul,mul_assoc]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl
    ((hk n d r).trans (mul_le_mul_of_nonneg_left (ha n hn d r) hK.le)))

/-- No small-density qualifier is needed at either extreme. -/
theorem size_control : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 20 ≤ n → ∀ d r : ℝ,
    size n d r ≤ C * ‖Finite.embed (state n d r)‖ := by
  obtain ⟨A,hA,ha⟩ := control
  obtain ⟨K,hK,hk⟩ := kinetic_control
  obtain ⟨P,hP,hp⟩ := potential_control
  obtain ⟨V,hV,hv⟩ := Eighth.eighth_bound
  refine ⟨(A+V*P)+K,by positivity,?_⟩
  intro n hn d r
  have hl := ha n hn d r 0
  rw [zero_smul,sub_zero] at hl
  rw [size,add_mul,add_mul,mul_assoc V,mul_add (cost _ _),mul_one]
  exact add_le_add (add_le_add ((le_add_of_nonneg_right (kineticCost_nonneg n d r)).trans hl)
    ((hv n hn d).trans (mul_le_mul_of_nonneg_left (hp n hn d r) hV.le))) (hk n hn d r)

#print axioms kinetic_control
#print axioms potential_control
#print axioms size_control

end ADM.Split.Squeeze.Band
