import TorusGravitonSurveyCircle
import TorusGravitonSurveyProfile
import TorusGravitonSurveyCluster

/-! # Control of phase and disk errors at a group of modes -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Survey
open Filter Set
open scoped Classical Topology ComplexConjugate
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
open LatticeCharge (Site)

private theorem turn_chord (x : ℝ) : ‖turn x - 1‖ = 2*|Real.sin x| := by
  have e : (turn x - 1)*Complex.exp ((x:ℂ)*Complex.I) =
      Complex.exp (-(x:ℂ)*Complex.I) - Complex.exp ((x:ℂ)*Complex.I) := by
    rw [turn,sub_mul,one_mul,← Complex.exp_add]
    congr 2
    ring
  have h := congrArg norm e
  rw [norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one] at h
  rw [h,← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sin,Complex.sin,
    norm_div,norm_mul,Complex.norm_I,mul_one,Complex.norm_two]
  ring

theorem turn_lipschitz (x y : ℝ) : ‖turn x - turn y‖ ≤ 2*|x-y| := by
  have e : turn x - turn y = (turn (x-y) - 1)*turn y := by
    rw [sub_mul,one_mul,← turn_add,sub_add_cancel]
  rw [e,norm_mul,turn_unit,mul_one,turn_chord]
  exact mul_le_mul_of_nonneg_left Real.abs_sin_le_abs two_pos.le

private theorem den_bound {b : ℝ} {u : ℂ} (hu : ‖u‖ < 1) :
    1 - |b| ≤ ‖1-(b:ℂ)*u‖ := by
  refine le_trans ?_ (norm_sub_norm_le 1 ((b:ℂ)*u))
  rw [norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact sub_le_sub_left (mul_le_of_le_one_right (abs_nonneg _) hu.le) _

private theorem disk_lipschitz {b : ℝ} (hb : |b| < 1) {u v : ℂ}
    (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) :
    ‖mob b u - mob b v‖ ≤ ‖u-v‖ / (1-|b|)^2 := by
  have e : (mob b u - mob b v) * ((1-(b:ℂ)*u)*(1-(b:ℂ)*v)) =
      ((1-b^2:ℝ):ℂ)*(u-v) := by
    rw [mob,mob]
    push_cast
    rw [sub_mul,← mul_assoc,div_mul_cancel₀ _ (mob_den hb hu),
      mul_comm (1-(b:ℂ)*u) (1-(b:ℂ)*v),← mul_assoc _ (1-(b:ℂ)*v),
      div_mul_cancel₀ _ (mob_den hb hv)]
    ring
  have h : ‖((1-b^2:ℝ):ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
    · exact sub_le_self _ (sq_nonneg _)
    · rw [← sq_abs]
      exact sub_nonneg.mpr (pow_lt_one₀ (abs_nonneg _) hb (by decide : 2 ≠ (0:ℕ))).le
  have hl := (sub_pos.mpr hb).le
  apply (le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr hb))).mpr
  calc
    _ ≤ ‖mob b u - mob b v‖ * ‖(1-(b:ℂ)*u)*(1-(b:ℂ)*v)‖ := by
      rw [sq,norm_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (den_bound hu) (den_bound hv) hl (norm_nonneg _)) (norm_nonneg _)
    _ ≤ _ := by
      rw [← norm_mul,e,norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) h

theorem profile_lipschitz (x t u v : ℝ) :
    ‖profile x t (turn u) - profile x t (turn v)‖ ≤
      2 * |u-v| / (1-|Real.tanh t|)^2 := by
  have h (r : ℝ) : ‖(Real.tanh x:ℂ) * turn r‖ < 1 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,turn_unit,mul_one]
    exact abs_tanh _
  refine (disk_lipschitz (abs_tanh t) (h u) (h v)).trans
    (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (abs_tanh _).le).trans (turn_lipschitz u v)

theorem center_profile (p : Edge.Parameters) (n : ℕ) (j : Tag) :
    signature (scene n p) j = profile p.2.1 p.2.2 (turn (center n j * lag p)) := by
  have hm (m : ℕ) : turn ((m:ℝ)*(carrier n * lag p)) = turn (carrier n * lag p)^m := by
    induction m with
    | zero => rw [Nat.cast_zero,zero_mul,turn_zero,pow_zero]
    | succ m ih => rw [Nat.cast_succ,add_mul,one_mul,turn_add,ih,pow_succ]
  change profile p.2.1 p.2.2
    (turn (carrier n * lag p) ^ multiple j * turn (offset j * lag p)) = _
  rw [center,add_mul,mul_assoc,turn_add,hm]

/-- An explicit uniform coefficient for the cluster error. -/
def spread (p : Edge.Parameters) : ℝ :=
  54 * |lag p| / (1 - |Real.tanh p.2.2|)^2

theorem cluster_bound (p : Edge.Parameters) {n : ℕ} {j : Probe} {i : Site}
    (hi : i ∈ group n j) :
    ‖profile p.2.1 p.2.2 (turn (Edge.angle (p.1 * siteFreq i) p.2.1 p.2.2)) -
      signature (scene n p) j.1‖ ≤ spread p / (n:ℝ)^2 := by
  have h : Edge.angle (p.1 * siteFreq i) p.2.1 p.2.2 = siteFreq i * lag p := by
    unfold lag Edge.angle
    ring
  rw [h,center_profile]
  refine (profile_lipschitz _ _ _ _).trans ?_
  rw [← sub_mul,abs_mul,spread,div_right_comm (54 * |lag p|)]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (group_error hi) (abs_nonneg _)) two_pos.le).trans_eq ?_
  ring

#print axioms turn_lipschitz
#print axioms profile_lipschitz
#print axioms center_profile
#print axioms cluster_bound

end ADM.Quantum.Osgood.Pair.Survey
