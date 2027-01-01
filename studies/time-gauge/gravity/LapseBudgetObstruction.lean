import LapseBudgetContact
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Weighted obstruction with no pointwise bounds on exceptional modes -/
noncomputable section
namespace ADM.LapseShell.Budget
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {k : Mode} {i : Axis} {r u v p q x y A C b : ℝ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {s : Array 3 E} {f : Mode → ℝ}

theorem cost_diverges : ¬ Summable (fun k : Mode => cost (height k)) := by
  apply critical (d:=3) (by decide) (c:=1) one_pos (fun k => (cost_pos (height_pos k)).le)
  intro k
  have hh := height_pos k
  rw [cost,mul_one_div,div_self (by positivity)]

theorem Allowance.finite (h : Allowance s f A) (hc : s.Contact b) (hb : 0 < b)
    (n : ℕ) (C : ℝ) (he : 14*C*b = 86*A+1) :
    (∑ k ∈ cube n, cost (height k)) ≤ sink 0 (power (s.unit 0)) +
      86 * (∑ k ∈ cube n, f k) + 14*C^2*(∑ k ∈ cube n, power (s.mark k)) := by
  have hg := congrArg (fun y => y*(∑ k ∈ cube n, cost (height k))) he
  linarith only [h.lower hc hb n C,h.upper n,hg]

omit [InnerProductSpace ℂ E] in
theorem mass_zero_iff : s.Mass 0 ↔ Summable fun k => power (s.mark k) := by
  simp [Array.Mass]

theorem obstruction (hm : s.Mass 0) (hb : 0 < b) (hc : s.Contact b)
    (h : Allowance s f A) : False := by
  let C := (86*A+1)/(14*b)
  have he : 14*C*b = 86*A+1 := by unfold C; field_simp
  have hp := mass_zero_iff.mp hm
  apply cost_diverges
  apply summable_of_sum_le (c:=sink 0 (power (s.unit 0)) +
    86 * (∑' k, f k) + 14*C^2*(∑' k, power (s.mark k)))
      (fun k => (cost_pos (height_pos k)).le)
  intro z
  obtain ⟨n,hs⟩ := fit z
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hs
    (fun k _ _ => (cost_pos (height_pos k)).le)) ((h.finite hc hb n C he).trans ?_)
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (h.sum.sum_le_tsum _ (fun k _ => h.pos k)) (by norm_num)))
    (mul_le_mul_of_nonneg_left (hp.sum_le_tsum _ (fun _ _ => power_nonneg _))
      (by positivity))
#print axioms cost_diverges
#print axioms Allowance.finite
#print axioms mass_zero_iff
#print axioms obstruction

end ADM.LapseShell.Budget
