import Formal.ClockWitnessAction

/-!
The parametrized optimal records cover every nonzero budget
up to the cost of a perfect record. Continuity alone suffices
for this assertion, including at a finite number of readings.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Witness
open Readout Resonance Register

variable {d : ℕ} [NeZero d]

open Filter Topology Real
variable (δ : ℝ)
def component (q : ZMod d) (a : ℝ) := (slopeAt a q)⁻¹ ^ 2
def numerator (d : ℕ) [NeZero d] (a : ℝ) := ∑ q : ZMod d, cost q * component q a

theorem formula (a : ℝ) :
    budget d δ a = δ^2 * (numerator d a / lengthSq (d:=d) (slopeAt a)) := by
  have n : 0 ≤ lengthSq (d:=d) (slopeAt a) :=
    sum_nonneg fun _ _ => sq_nonneg _
  simp only [budget,record,memory,written_cost,levelAt,div_pow,Real.sq_sqrt n,
    numerator,component,mul_div_assoc',← sum_div]

theorem continuous_component (q : ZMod d) :
    ContinuousOn (component q) (Set.Ici 0) := by
  have h : ContinuousOn (fun a => slopeAt a q) (Set.Ici 0) :=
    continuousOn_const.add (continuousOn_id.mul continuousOn_const)
  exact (h.inv₀ (fun a p => (slope_pos a p q).ne')).pow 2

theorem continuous_budget : ContinuousOn (budget d δ) (Set.Ici 0) := by
  have x : ContinuousOn (fun a => lengthSq (d:=d) (slopeAt a)) (Set.Ici 0) :=
    continuousOn_finset_sum univ (fun q _ => continuous_component q)
  have y : ContinuousOn (numerator d) (Set.Ici 0) :=
    continuousOn_finset_sum univ (fun q _ => continuousOn_const.mul (continuous_component q))
  have k := y.div x (fun a p => (length_pos _ (slope_pos a p)).ne')
  rw [show budget d δ = _ from funext (formula (d:=d) δ)]
  exact continuousOn_const.mul k

theorem small {q : ZMod d} (p : q ≠ 0) :
    Tendsto (component q) atTop (𝓝 0) := by
  have h : Tendsto (fun a : ℝ => slopeAt a q) atTop atTop :=
    tendsto_atTop_mono (fun a => le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1))
      (tendsto_id.atTop_mul_const (cost_pos p))
  have k := (tendsto_inv_atTop_zero.comp h).pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at k
  exact k

theorem bottom : Tendsto (budget d δ) atTop (𝓝 0) := by
  have h : Tendsto (numerator d) atTop (𝓝 (∑ _ : ZMod d, (0:ℝ))) := by
    refine tendsto_finset_sum univ (fun q _ => ?_)
    by_cases p : q = 0
    · simp [p,cost]
    simpa using (small p).const_mul (cost q)
  simp only [sum_const_zero] at h
  let k : ZMod d → ℝ := fun q => if q = 0 then 1 else 0
  have r : Tendsto (fun a => lengthSq (d:=d) (slopeAt a)) atTop (𝓝 (∑ q, k q)) := by
    refine tendsto_finset_sum (f:=component) univ (fun q _ => ?_)
    by_cases p : q = 0
    · rw [p,show component (0:ZMod d) = fun _ => (1:ℝ) from funext fun a => by
        simp [component,slopeAt,cost]]
      simp [k]
    simpa only [k,if_neg p] using small p
  simp only [k,sum_ite_eq',mem_univ,if_true] at r
  have z := (h.div r one_ne_zero).const_mul (δ^2)
  rw [zero_div,mul_zero] at z
  exact z.congr (fun a => (formula _ _).symm)

theorem coverage {b : ℝ} (p : 0 < b) (h : b ≤ δ^2 * spread d) :
    ∃ a : ℝ, 0 ≤ a ∧ budget d δ a = b := by
  obtain ⟨k,q,r⟩ := ((eventually_ge_atTop 0).and ((bottom (d:=d) δ).eventually
    (gt_mem_nhds p))).exists
  have z := intermediate_value_Icc' q ((continuous_budget (d:=d) δ).mono
    (Set.Icc_subset_Ici_self (b:=k)))
  rw [full_budget] at z
  obtain ⟨a,u,v⟩ := z (show b ∈ Set.Icc _ _ from ⟨le_of_lt r,h⟩)
  exact ⟨a,u.1,v⟩

end ClockNetwork.Witness
