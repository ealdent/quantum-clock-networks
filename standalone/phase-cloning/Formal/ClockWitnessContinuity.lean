import Formal.ClockWitnessSixScore

/-!
Pair agreement in the optimal construction runs continuously
from the unconstrained solution to perfect agreement. The
supporting slopes give the exact endpoint as well.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Witness
open Readout Resonance Register

variable {d : ℕ} [NeZero d]

open Filter Topology
def term (q : ZMod d) (a : ℝ) := (price a q)⁻¹
def peak (q : ZMod d) : ℝ := if q = 0 then 1 else 0

theorem continuous_price (q : ZMod d) :
    ContinuousOn (term q) (Set.Ici 0) := by
  have h : ContinuousOn (fun a => price a q) (Set.Ici 0) :=
    continuousOn_const.add (continuousOn_id.mul continuousOn_const)
  exact h.inv₀ (fun _ p => (price_pos p q).ne')

theorem continuous_accuracy :
    ContinuousOn (accuracy d) (Set.Ici 0) := by
  have x : ContinuousOn (fun a => lengthSq (d:=d) (price a)) (Set.Ici 0) :=
    continuousOn_finset_sum univ (fun q _ => (continuous_price q).pow 2)
  have y : ContinuousOn (size d) (Set.Ici 0) :=
    continuousOn_finset_sum univ (fun q _ => continuousOn_const.mul ((continuous_price q).pow 2))
  rw [show accuracy d = _ from funext (agreement_formula (d:=d))]
  exact x.div y (fun _ p => (size_pos p).ne')

theorem limit_term (q : ZMod d) : Tendsto (term q) atTop (𝓝 (peak q)) := by
  by_cases e : q = 0
  · subst q
    simp [show term (0:ZMod d) = fun _ => (1:ℝ) from funext fun a => by simp [term,price_zero],
      peak]
  have g : Tendsto (fun a : ℝ => price a q) atTop atTop :=
    tendsto_atTop_mono (fun a => le_add_of_nonneg_left (inv_pos.mpr (cap_pos q)).le)
      (tendsto_id.atTop_mul_const (excess_pos e))
  rw [peak,if_neg e]
  exact tendsto_inv_atTop_zero.comp g

theorem factor_limit : Tendsto (factor d) atTop (𝓝 (1/(d:ℝ))) := by
  have k : Tendsto (fun a => ∑ q : ZMod d, term q a) atTop (𝓝 (∑ q : ZMod d, peak q)) :=
    tendsto_finset_sum univ (fun q _ => limit_term q)
  simp only [peak,sum_ite_eq',mem_univ,if_true] at k
  exact k.div_const _

theorem accuracy_limit : Tendsto (accuracy d) atTop (𝓝 1) := by
  have x : Tendsto (fun a => lengthSq (d:=d) (price a))
      atTop (𝓝 (∑ q : ZMod d, peak q ^ 2)) :=
    tendsto_finset_sum univ (fun q _ => (limit_term q).pow 2)
  have y : Tendsto (size d) atTop (𝓝 (∑ q : ZMod d, (capacity q)⁻¹ * peak q ^ 2)) :=
    tendsto_finset_sum univ (fun q _ => ((limit_term q).pow 2).const_mul _)
  have z (q : ZMod d) : peak q ^ 2 = peak q := by simp [peak]
  simp only [z] at x y
  simp only [peak,mul_ite,mul_zero,mul_one,sum_ite_eq',mem_univ,if_true,
    full_capacity,inv_one] at x y
  rw [show accuracy d = _ from funext (agreement_formula (d:=d))]
  simpa only [div_one] using x.div y one_ne_zero

theorem range_of_accuracy {b : ℝ} (p : accuracy d 0 ≤ b) (h : b < 1) :
    ∃ a : ℝ, 0 ≤ a ∧ accuracy d a = b := by
  obtain ⟨k,q,r⟩ := ((eventually_ge_atTop 0).and ((accuracy_limit (d:=d)).eventually
    (lt_mem_nhds h))).exists
  have z := intermediate_value_Icc q ((continuous_accuracy (d:=d)).mono
    (Set.Icc_subset_Ici_self (b:=k)))
  obtain ⟨a,u,v⟩ := z (show b ∈ Set.Icc _ _ from ⟨p,le_of_lt r⟩)
  exact ⟨a,u.1,v⟩

end ClockNetwork.Witness
