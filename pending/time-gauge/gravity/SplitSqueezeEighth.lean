import SplitSqueezeEighthFloor
import SplitSqueezeTenTop

/-! # The pure curvature term survives displacement at every amplitude -/
noncomputable section
namespace ADM.Split.Squeeze.Eighth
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
open scoped InnerProductSpace

theorem extract (n : ℕ) (d : ℝ) :
    ⟪Finite.embed (pure n),Finite.embed (value n d potential)⟫_ℂ =
      (d:ℂ)^8 * ⟪Finite.embed (pure n),Finite.embed (pure n)⟫_ℂ := by
  have h := (pure_degree n).mono (S:=fun l => l.length ≤ 8) (fun _ h => h.le)
  rw [value,degree_wick h]
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,inner_sum,inner_smul_right]
  rw [sum_eq_single_of_mem 8 (by decide : 8 ∈ range (8+1)),top_wick (pure_degree n)]
  · rfl
  intro k _ hk
  rw [Finite.realizes.inner,pure,block_gram_degree (Ne.symm hk) (pure_degree n) (degree_length _ _ _),
    mul_zero]

theorem displaced (n : ℕ) (d : ℝ) :
    d^8 * ‖Finite.embed (pure n)‖ ≤ ‖Finite.embed (value n d potential)‖ := by
  rcases eq_or_ne ‖Finite.embed (pure n)‖ 0 with h|h
  · rw [h,mul_zero]; exact norm_nonneg _
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h))
  have b := norm_inner_le_norm (𝕜:=ℂ) (Finite.embed (pure n)) (Finite.embed (value n d potential))
  rw [extract,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    (show Even 8 from ⟨4,rfl⟩).pow_abs,inner_self_eq_norm_sq_to_K,norm_pow,
    RCLike.norm_of_nonneg (norm_nonneg _)] at b
  exact le_trans (le_of_eq (by ring)) b

theorem eighth_bound : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 20 ≤ n → ∀ (d : ℝ),
    cost n d * (d^2 * count n)^3 ≤ C * ‖Finite.embed (value n d potential)‖ := by
  have hb := bound_pos
  have hc := coefficient_pos
  refine ⟨4 * bound / coefficient,by positivity,?_⟩
  intro n hn d
  rw [div_mul_eq_mul_div,le_div_iff₀ hc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (displaced n d) (by positivity))
  have h := mul_le_mul_of_nonneg_left (pure_floor hn) (show 0 ≤ d^8 by positivity)
  refine le_trans (le_of_eq ?_) (h.trans_eq (by ring))
  rw [cost,←Real.sq_sqrt (count_pos n).le,Real.sqrt_sq (Real.sqrt_nonneg _)]
  ring

#print axioms extract
#print axioms displaced
#print axioms eighth_bound

end ADM.Split.Squeeze.Eighth
