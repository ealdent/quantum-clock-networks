import GowdyRelative

/-! # Exact overlap of two infinite-product squeezed states -/
noncomputable section
namespace ADM.Gowdy.Product
open Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 250000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {h : Vacuum H} {U V : ℕ → Op H}

theorem overlap_limit (hu : Restricted h U) (hv : Restricted h V) :
    Tendsto (fun n => ∏ i ∈ Finset.range n, ‖⟪U i h.val,V i h.val⟫_ℂ‖) atTop
      (𝓝 ‖⟪implement h U hu (ket (reference h)),implement h V hv (ket (reference h))⟫_ℂ‖) := by
  have ht := ((implement_tendsto h U hu (ket (reference h))).inner
    (𝕜 := ℂ) (implement_tendsto h V hv (ket (reference h)))).norm
  refine ht.congr fun n => ?_
  have ha (A : ℕ → Op H) (i : ℕ) (hi : n ≤ i) :
      (change (Finset.range n) A (reference h)).val i = h.val := by
    rw [change_apply, if_neg (show i ∉ Finset.range n by simpa using hi)]
    rfl
  rw [cutoff_ket,cutoff_ket,inner_ket _ _ (ha U) (ha V),norm_prod]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [change_apply,change_apply,if_pos hi,if_pos hi]; rfl

theorem overlap_exp (hu : Restricted h U) (hv : Restricted h V)
    (a : ℕ → ℝ) (ha : Summable a)
    (he : ∀ i, ‖⟪U i h.val,V i h.val⟫_ℂ‖ = Real.exp (a i)) :
    ‖⟪implement h U hu (ket (reference h)),implement h V hv (ket (reference h))⟫_ℂ‖ =
      Real.exp (∑' i, a i) := by
  apply tendsto_nhds_unique (overlap_limit hu hv)
  refine (Real.continuous_exp.continuousAt.tendsto.comp ha.hasSum.tendsto_sum_nat).congr fun n => ?_
  simp only [Function.comp_apply,Real.exp_sum,he]

#print axioms overlap_limit
#print axioms overlap_exp
end ADM.Gowdy.Product

namespace ADM.Gowdy.Fock
open Weyl Product UV
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1100000

def loss (M : Step) : ℝ := Real.log (1 + ‖M.beta‖^2) / 4

theorem log_weight (M : Step) (h : M.det = 1) : weight M = Real.exp (-loss M) := by
  have hp := weight_pos M h
  have he : weight M^4 * (1+‖M.beta‖^2) = 1 := by
    linear_combination weight_fourth M h
  have hl := congrArg Real.log he
  rw [Real.log_mul (by positivity) (by positivity),Real.log_one,Real.log_pow] at hl
  norm_num at hl
  have hh : -loss M = Real.log (weight M) := by unfold loss; linarith
  rw [hh,Real.exp_log hp]

theorem loss_bounds (M : Step) : 0 ≤ loss M ∧ loss M ≤ ‖M.beta‖^2 / 4 := by
  have hr := Real.log_le_sub_one_of_pos (show 0 < 1+‖M.beta‖^2 by positivity)
  exact ⟨div_nonneg (Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg _))) (by norm_num),
    div_le_div_of_nonneg_right (by linarith) (by norm_num)⟩

theorem loss_sum (m : ℕ → Step) (h : Summable (fun i => ‖(m i).beta‖^2)) :
    Summable (fun i => loss (m i)) :=
  Summable.of_nonneg_of_le (fun _ => (loss_bounds _).1) (fun _ => (loss_bounds _).2)
    (h.div_const 4)

#print axioms log_weight
#print axioms loss_bounds
#print axioms loss_sum
end ADM.Gowdy.Fock
