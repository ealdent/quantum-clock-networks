import GowdyVolumeForceUniform
import GowdyVolumeSmoothLimit
import GowdyVolumeSubtract

/-! # Variational bounds for a kinetic plus exponential potential model

A minimizing vector at one log area defines an affine upper support
in the exponential variable. Evaluating at the right endpoint turns
a lower bound on the potential into a lower bound on every secant. -/
noncomputable section
namespace ADM.Gowdy.VolumeMovFloor
open Filter Set
open VolumeGraph (Refines fixed)
open VolumeMoving (physical physicalT physicalV physicalSplit)
open VolumeRotor (lattice)
open VolumeProp (Model)
open VolumeConvex (Split)
open VolumeSubtract (Cut optimal ground ground_lower ground_nonneg ground_vector physical_nontrivial)
open VolumeAccel (mean mean_add mean_scale)
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 600000
set_option maxRecDepth 3000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {A : Model E} {T V : E →L[ℂ] E} (h : Split A T V)

include h

theorem form (t : ℝ) (x : E) :
    mean (A.C t) x = mean T x + Real.exp (2*t) * mean V x := by
  rw [h.C,mean_add,mean_scale,two_mul,Real.exp_add,sq]

variable [Nontrivial E] [FiniteDimensional ℂ E]

theorem support (b : ℝ) :
    ∃ x : E, ‖x‖ = 1 ∧
      ground A b = mean T x + Real.exp (2*b) * mean V x ∧
      ∀ a : ℝ, ground A a ≤ mean T x + Real.exp (2*a) * mean V x := by
  obtain ⟨x,hx,ex⟩ := ground_vector A b
  refine ⟨x,hx,?_,fun a => ?_⟩
  · rw [← form h,mean,ex,inner_smul_right,inner_self_eq_norm_sq_to_K,hx]
    simp
  · rw [← form h]
    simpa only [hx,one_pow,mul_one] using ground_lower A a x

theorem comparison {a b : ℝ} (hab : a ≤ b) :
    ground A a ≤ ground A b ∧ ground A b ≤ Real.exp (2*(b-a)) * ground A a := by
  constructor
  · obtain ⟨x,_,hx,hx'⟩ := support h b
    rw [hx]
    exact (hx' a).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by linarith only [hab])) (h.V_pos x)))
  obtain ⟨x,_,hx,hx'⟩ := support h a
  rw [hx,mul_add,← mul_assoc (Real.exp _) (Real.exp _),← Real.exp_add,
    show 2*(b-a)+2*a = 2*b by ring]
  exact (hx' b).trans (add_le_add
    (le_mul_of_one_le_left (h.T_pos x) (Real.one_le_exp_iff.mpr (by linarith only [hab])))
    le_rfl)

theorem concave (s : ℝ) :
    ConcaveOn ℝ (Ioi (0:ℝ)) (fun r => ground A (Real.log r/2) / s^2) := by
  refine ⟨convex_Ioi _,?_⟩
  intro x hx y hy a b ha hb hab
  have hz : 0 < a • x + b • y := (convex_Ioi (0:ℝ)) hx hy ha hb hab
  obtain ⟨z,_,he,hu⟩ := support h (Real.log (a • x + b • y)/2)
  have hp {r : ℝ} (hr : 0 < r) : ground A (Real.log r/2) ≤ mean T z + r * mean V z := by
    simpa only [show 2 * (Real.log r/2) = Real.log r by ring,Real.exp_log hr] using
      hu (Real.log r/2)
  rw [show 2 * (Real.log (a • x + b • y) / 2) = Real.log (a • x + b • y) by ring,
    Real.exp_log hz] at he
  simp only [smul_eq_mul] at he ⊢
  rw [he,← mul_div_assoc,← mul_div_assoc,← add_div]
  refine div_le_div_of_nonneg_right
    ((add_le_add (mul_le_mul_of_nonneg_left (hp hx) ha)
      (mul_le_mul_of_nonneg_left (hp hy) hb)).trans_eq ?_) (sq_nonneg _)
  linear_combination mean T z * hab

theorem slope {s a b c D : ℝ} (hs : 0 < s) (hab : a ≤ b)
    (hD : ground A b / s^2 ≤ D)
    (hc : ∀ x : E, ‖x‖ = 1 → mean T x ≤ D*s^2 → c*s^2 ≤ mean V x) :
    c * (Real.exp (2*b) - Real.exp (2*a)) ≤ ground A b / s^2 - ground A a / s^2 := by
  obtain ⟨x,hx,he,hu⟩ := support h b
  have hk : mean T x ≤ D*s^2 :=
    (le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le (h.V_pos x))).trans
      (he.ge.trans ((div_le_iff₀ (sq_pos_of_pos hs)).mp hD))
  have hi := mul_le_mul_of_nonneg_right (hc x hx hk)
    (sub_nonneg.mpr (Real.exp_le_exp.mpr (show 2*a ≤ 2*b by linarith only [hab])))
  rw [← sub_div,le_div_iff₀ (sq_pos_of_pos hs),he]
  linarith only [hi,hu a]

#print axioms form
#print axioms support
#print axioms comparison
#print axioms concave
#print axioms slope
end ADM.Gowdy.VolumeMovFloor
