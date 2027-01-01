import TorusAtlasCoordinates
import Mathlib.Analysis.Normed.Operator.Prod

/-! # Operator-norm convergence of the weakened finite-section maps -/
noncomputable section
namespace ADM.Quantum.TorusAtlas
open TorusSpace Wheeler Filter
open LatticeLift LatticeReduced
open LatticeCharge (Site Data idx)
open LatticeChart (Mat Cost Mcost Modes Shape base affine amount prepare
  linked system Complement Regular scalarEq vectorEq)
open LatticeAtlas (Free Profile Patch Represents Sequence coefficient envelope loss
  loss_one loss_pos lighter lighter_apply lighter_norm angles)
open TorusModuli (Hom uniform)
open TensorForm (Index)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 820000
variable {s c t : ℝ} {d : State}

theorem cutoff_bound {ε : ℝ} (hε : 0 ≤ ε) (S : Finset Site)
    (hS : ∀ i, LatticeAtlas.site i ∉ S → 1 / loss i ≤ ε) :
    ‖weaken.comp (cutoff S) - weaken‖ ≤ ε := by
  have tail (x : Sequence) : ‖lighter (keep S x) - lighter x‖ ≤ ε * ‖x‖ := by
    apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
    intro i
    rw [BoundedContinuousFunction.sub_apply,lighter_apply,lighter_apply,keep_apply]
    split
    · rw [sub_self,norm_zero]
      positivity
    · rename_i hi
      rw [zero_div,zero_sub,norm_neg,norm_div,Real.norm_eq_abs (loss i),
        abs_of_pos (loss_pos i),div_eq_inv_mul,← one_div]
      exact mul_le_mul (hS _ hi) (x.norm_coe_le_norm _) (norm_nonneg _) hε
  refine ContinuousLinearMap.opNorm_le_bound _ hε fun y => ?_
  have hx := (tail y.2.1.2).trans (mul_le_mul_of_nonneg_left
    ((norm_snd_le y.2.1).trans ((norm_fst_le y.2).trans (norm_snd_le y))) hε)
  have hp := (tail y.2.2.2).trans (mul_le_mul_of_nonneg_left
    ((norm_snd_le y.2.2).trans ((norm_snd_le y.2).trans (norm_snd_le y))) hε)
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,weaken_apply,
    weaken_apply,cutoff_apply]
  have hz := mul_nonneg hε (norm_nonneg y)
  simp only [Prod.mk_sub_mk,sub_self,Prod.norm_def,norm_zero,max_le_iff] at hx hp hz ⊢
  exact ⟨hz,⟨hz,hx⟩,hz,hp⟩

theorem operator_limit :
    Tendsto (fun S => weaken.comp (cutoff S)) atTop (𝓝 weaken) := by
  refine (Metric.tendsto_nhds (a:=weaken) (u:=fun S => weaken.comp (cutoff S))).mpr ?_
  intro ε hε
  have m := eventually_cofinite.mp
    (LatticeAtlas.reciprocal_sum.tendsto_cofinite_zero.eventually (gt_mem_nhds (half_pos hε)))
  refine eventually_atTop.mpr ⟨m.toFinset.image LatticeAtlas.site,fun S hS => ?_⟩
  refine lt_of_eq_of_lt (dist_eq_norm (weaken.comp (cutoff S)) weaken) ?_
  refine (cutoff_bound (half_pos hε).le S ?_).trans_lt (half_lt_self hε)
  intro i hi
  exact le_of_lt (by
    by_contra e
    exact hi (hS (Finset.mem_image_of_mem _ (m.mem_toFinset.mpr e))))

def carry (L : State →L[ℝ] State) := L.prodMap (ContinuousLinearMap.id ℝ Point)

theorem carry_apply (L : State →L[ℝ] State) (y : State × Point) :
    carry L y = (L y.1,y.2) := rfl

theorem joint_limit :
    Tendsto (fun S => carry (weaken.comp (cutoff S))) atTop (𝓝 (carry weaken)) := by
  have h : Continuous carry :=
    (ContinuousLinearMap.prodMapL ℝ State State Point Point).continuous.comp
      (continuous_id.prodMk continuous_const)
  exact (h.tendsto _).comp operator_limit

#print axioms operator_limit
#print axioms joint_limit
end ADM.Quantum.TorusAtlas
