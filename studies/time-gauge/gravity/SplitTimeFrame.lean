import SplitTimeFrameBuild
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Rank-one clock effects and the exact Parseval identity -/
noncomputable section
namespace ADM.Split.Clock
open Finset
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 900000
set_option maxRecDepth 2200

namespace TimeFrame
variable {m : ℕ} {E : Fin m → ℝ}

/-- The columns of the normalized tick matrix are orthonormal. -/
theorem tick_pair (F : TimeFrame E) (i l : Fin m) :
    ∑ a, conj (F.tick a i) * F.tick a l = if i = l then (1:ℂ) else 0 := by
  have hn : (F.n:ℂ) ≠ 0 := by exact_mod_cast F.pos.ne'
  calc
    _ = (Real.sqrt F.n : ℂ)⁻¹ ^ 2 *
        ∑ a, conj (phase (E i) (F.time a)) * phase (E l) (F.time a) := by
      rw [mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [tick_apply,tick_apply,map_mul,map_inv₀,Complex.conj_ofReal]
      ring
    _ = _ := by
      rw [F.tight,inv_pow,←Complex.ofReal_pow,Real.sq_sqrt (Nat.cast_nonneg _),
        Complex.ofReal_natCast]
      split
      · exact inv_mul_cancel₀ hn
      exact mul_zero _

theorem reconstruct (F : TimeFrame E) (c : ℓ²(Fin m,ℂ)) :
    ∑ a, ⟪F.tick a,c⟫_ℂ • F.tick a = c := by
  refine lp.ext (funext fun l => ?_)
  simp only [lp.coeFn_sum,Finset.sum_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
    lp.inner_eq_tsum,tsum_fintype,RCLike.inner_apply,Finset.sum_mul,mul_assoc]
  rw [sum_comm]
  simp only [←mul_sum,F.tick_pair,mul_ite,mul_one,mul_zero,
    sum_ite_eq',mem_univ,if_true]

/-- The positive operator attached to one time label. -/
def effect (F : TimeFrame E) (a : Fin F.n) : ℓ²(Fin m,ℂ) →L[ℂ] ℓ²(Fin m,ℂ) :=
  (innerSL ℂ (F.tick a)).smulRight (F.tick a)

theorem effect_apply (F : TimeFrame E) (a : Fin F.n) (c : ℓ²(Fin m,ℂ)) :
    F.effect a c = ⟪F.tick a,c⟫_ℂ • F.tick a := rfl

theorem effect_probability (F : TimeFrame E) (a : Fin F.n) (c : ℓ²(Fin m,ℂ)) :
    ⟪c,F.effect a c⟫_ℂ = (‖⟪F.tick a,c⟫_ℂ‖^2 : ℝ) := by
  rw [effect_apply,inner_smul_right,←inner_conj_symm c (F.tick a),Complex.mul_conj,
    Complex.normSq_eq_norm_sq]

theorem effect_positive (F : TimeFrame E) (a : Fin F.n) :
    IsSelfAdjoint (F.effect a) ∧ ∀ c, 0 ≤ (⟪c,F.effect a c⟫_ℂ).re := by
  constructor
  · apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    intro x y
    change ⟪F.effect a x,y⟫_ℂ = ⟪x,F.effect a y⟫_ℂ
    rw [effect_apply,effect_apply,inner_smul_left,inner_smul_right,inner_conj_symm,mul_comm]
  intro c
  rw [effect_probability,Complex.ofReal_re]
  exact sq_nonneg _

theorem tick_ne_zero (F : TimeFrame E) (hm : 0 < m) (a : Fin F.n) : F.tick a ≠ 0 := by
  intro h
  let i : Fin m := ⟨0,hm⟩
  have he : F.tick a i = 0 := congrArg (fun z : ℓ²(Fin m,ℂ) => z i) h
  have hs : (Real.sqrt F.n : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by exact_mod_cast F.pos))
  rw [tick_apply] at he
  exact mul_ne_zero (inv_ne_zero hs) (Complex.exp_ne_zero _) he

theorem effect_rank (F : TimeFrame E) (hm : 0 < m) (a : Fin F.n) :
    Module.finrank ℂ (LinearMap.range (F.effect a).toLinearMap) = 1 := by
  have ht := F.tick_ne_zero hm a
  have he : LinearMap.range (F.effect a).toLinearMap = Submodule.span ℂ {F.tick a} := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact Submodule.mem_span_singleton.mpr ⟨⟪F.tick a,x⟫_ℂ,rfl⟩
    apply Submodule.span_le.mpr
    intro x hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    refine ⟨(⟪F.tick a,F.tick a⟫_ℂ)⁻¹ • F.tick a,?_⟩
    change F.effect a _ = F.tick a
    rw [effect_apply,inner_smul_right,inv_mul_cancel₀ (inner_self_ne_zero.mpr ht),one_smul]
  rw [he]
  exact finrank_span_singleton ht

theorem effect_sum (F : TimeFrame E) :
    ∑ a, F.effect a = (1 : ℓ²(Fin m,ℂ) →L[ℂ] ℓ²(Fin m,ℂ)) := by
  apply ContinuousLinearMap.ext
  intro c
  rw [ContinuousLinearMap.sum_apply]
  exact F.reconstruct c

theorem parseval (F : TimeFrame E) (c : ℓ²(Fin m,ℂ)) :
    ∑ a, ‖⟪F.tick a,c⟫_ℂ‖^2 = ‖c‖^2 := by
  have he : (∑ a, F.effect a c) = c := F.reconstruct c
  have h := congrArg (fun z => (⟪c,z⟫_ℂ).re) he
  simp only [inner_sum,effect_probability,Complex.re_sum,Complex.ofReal_re] at h
  exact h.trans (inner_self_eq_norm_sq (𝕜:=ℂ) _)

#print axioms tick_pair
#print axioms reconstruct
#print axioms effect
#print axioms effect_apply
#print axioms effect_probability
#print axioms effect_positive
#print axioms tick_ne_zero
#print axioms effect_rank
#print axioms effect_sum
#print axioms parseval
end TimeFrame
end ADM.Split.Clock
