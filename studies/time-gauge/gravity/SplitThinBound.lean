import SplitThinConvex

/-! # Weighted orthogonality and unavoidable limits on each label weight -/
noncomputable section
namespace ADM.Split.Clock
open Finset
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 900000
set_option maxRecDepth 2200

namespace ThinFrame
variable {m : ℕ} {E : Fin m → ℝ} {F : TimeFrame E}

theorem active_total (W : ThinFrame F) : ∑ a ∈ W.active, W.p a = 1 := by
  rw [active,sum_filter_of_ne]
  · exact W.total
  intro a _ ha
  exact (W.nonneg _).lt_of_ne ha.symm

theorem tick_pair (W : ThinFrame F) (i l : Fin m) :
    ∑ a, conj (W.tick a i) * W.tick a l = if i = l then (1:ℂ) else 0 := by
  rw [←W.tight]
  refine sum_congr rfl fun a _ => ?_
  rw [tick_apply,tick_apply,map_mul,Complex.conj_ofReal]
  have hs : (Real.sqrt (W.p a) : ℂ)^2 = (W.p a:ℂ) := by
    rw [←Complex.ofReal_pow,Real.sq_sqrt (W.nonneg a)]
  linear_combination (conj (phase (E i) (F.time a)) * phase (E l) (F.time a)) * hs

theorem reconstruct (W : ThinFrame F) (c : ℓ²(Fin m,ℂ)) :
    ∑ a, ⟪W.tick a,c⟫_ℂ • W.tick a = c := by
  refine lp.ext (funext fun l => ?_)
  simp only [lp.coeFn_sum,Finset.sum_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
    lp.inner_eq_tsum,tsum_fintype,RCLike.inner_apply,Finset.sum_mul,mul_assoc]
  rw [sum_comm]
  simp only [←mul_sum,W.tick_pair,mul_ite,mul_one,mul_zero,
    sum_ite_eq',mem_univ,if_true]

private theorem overlap (x c : ℓ²(Fin m,ℂ)) :
    ⟪c,⟪x,c⟫_ℂ • x⟫_ℂ = (‖⟪x,c⟫_ℂ‖^2 : ℝ) := by
  rw [inner_smul_right,←inner_conj_symm c x,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem parseval (W : ThinFrame F) (c : ℓ²(Fin m,ℂ)) :
    ∑ a, ‖⟪W.tick a,c⟫_ℂ‖^2 = ‖c‖^2 := by
  have h := congrArg (fun z => (⟪c,z⟫_ℂ).re) (W.reconstruct c)
  simp only [inner_sum,overlap,Complex.re_sum,Complex.ofReal_re] at h
  exact h.trans (inner_self_eq_norm_sq (𝕜:=ℂ) _)

theorem tick_norm_sq (W : ThinFrame F) (a : Fin F.n) :
    ‖W.tick a‖^2 = (m:ℝ) * W.p a := by
  rw [←(state_hasSum (W.tick a)).tsum_eq,tsum_fintype]
  simp only [tick_apply,norm_mul,phase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (W.nonneg a),sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]

theorem tick_off (W : ThinFrame F) {a : Fin F.n} (ha : a ∉ W.active) : W.tick a = 0 := by
  have hz : W.p a = 0 := le_antisymm (not_lt.mp (mt (W.mem_active a).mpr ha)) (W.nonneg a)
  refine lp.ext (funext fun i => ?_)
  rw [tick_apply,hz,Real.sqrt_zero,Complex.ofReal_zero,zero_mul]
  rfl

theorem active_parseval (W : ThinFrame F) (c : ℓ²(Fin m,ℂ)) :
    ∑ a ∈ W.active, ‖⟪W.tick a,c⟫_ℂ‖^2 = ‖c‖^2 := by
  rw [←W.parseval c]
  exact sum_subset (subset_univ _) fun a _ ha => by simp [W.tick_off ha]

/-- Each measurement vector has squared norm at most one by Parseval
against itself. Its squared norm is precisely m times its label weight. -/
theorem le_inv (W : ThinFrame F) (hm : 0 < m) (a : Fin F.n) : W.p a ≤ 1 / (m:ℝ) := by
  have h := (single_le_sum (f:=fun b => ‖⟪W.tick b,W.tick a⟫_ℂ‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ a)).trans_eq (W.parseval (W.tick a))
  rw [inner_self_eq_norm_sq_to_K,norm_pow] at h
  change (‖(‖W.tick a‖ : ℂ)‖^2)^2 ≤ ‖W.tick a‖^2 at h
  rw [Complex.norm_real,Real.norm_eq_abs,abs_norm] at h
  have h₁ : ‖W.tick a‖^2 ≤ 1 := by nlinarith [sq_nonneg (‖W.tick a‖^2-1)]
  rw [tick_norm_sq] at h₁
  exact (le_div_iff₀ (by exact_mod_cast hm : 0 < (m:ℝ))).mpr (by rwa [mul_comm])

theorem active_lower (W : ThinFrame F) : m ≤ W.active.card := by
  by_cases hm : 0 < m
  · have h : (1:ℝ) ≤ (W.active.card:ℝ) * (1 / (m:ℝ)) := by
      rw [←nsmul_eq_mul,←sum_const]
      exact W.active_total.symm.trans_le (sum_le_sum fun a _ => W.le_inv hm a)
    rw [←mul_div_assoc,mul_one,le_div_iff₀ (by exact_mod_cast hm : 0 < (m:ℝ)),one_mul] at h
    exact_mod_cast h
  omega

#print axioms active_total
#print axioms tick_pair
#print axioms reconstruct
#print axioms parseval
#print axioms tick_norm_sq
#print axioms tick_off
#print axioms active_parseval
#print axioms le_inv
#print axioms active_lower
end ThinFrame
end ADM.Split.Clock
