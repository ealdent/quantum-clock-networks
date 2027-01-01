import ClockFlow.DampedPair
import Mathlib.Analysis.Calculus.MeanValue

/-! A conserved positive weight bounds speed uniformly in both directions.
This holds without an inverse for B or a bound on its negative powers. -/
noncomputable section
namespace ClockFlow.Balance
open Real
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A B J L K : E →L[ℝ] E} {x : E} {t δ : ℝ}
variable [CompleteSpace E]

def path (L : E →L[ℝ] E) (x : E) (t : ℝ) :=
  (NormedSpace.exp ℝ (t • L)) x

omit [CompleteSpace E] in
theorem start (L : E →L[ℝ] E) (x : E) : path L x 0 = x := by
  simp [path]

theorem retrace (L : E →L[ℝ] E) (x : E) (t : ℝ) : path L (path L x t) (-t) = x := by
  unfold path
  rw [← ContinuousLinearMap.mul_apply, neg_smul, ← NormedSpace.exp_add_of_commute
    (Commute.refl _).neg_left, neg_add_cancel,NormedSpace.exp_zero,ContinuousLinearMap.one_apply]

theorem live (k : x ≠ 0) (L : E →L[ℝ] E) (t : ℝ) : path L x t ≠ 0 := by
  intro p
  have b := retrace L x t
  rw [p, path,map_zero] at b
  exact k b.symm

theorem speed (L : E →L[ℝ] E) (x : E) (t : ℝ) :
    HasDerivAt (path L x) (L (path L x t)) t := by
  simpa [path] using (hasDerivAt_exp_smul_const' L t).clm_apply (hasDerivAt_const t x)

theorem after (B L : E →L[ℝ] E) (x : E) (t : ℝ) :
    HasDerivAt (fun s => B (path L x s)) (B (L (path L x t))) t := by
  simpa using (hasDerivAt_const t B).clm_apply (speed L x t)

namespace Energy
variable (e : Energy B L K)
include e

theorem conserved (x : E) (t : ℝ) :
    inner ℝ (path L x t) (B (path L x t)) = inner ℝ x (B x) := by
  let f (s : ℝ) := inner ℝ (path L x s) (B (path L x s))
  have df (s : ℝ) : HasDerivAt f 0 s := by
    have d := (speed L x s).inner ℝ (after B L x s)
    rw [e.weight.symm,real_inner_comm (B _) (L _),e.balance,zero_add] at d
    exact d
  have h := is_const_of_deriv_eq_zero (fun s => (df s).differentiableAt)
    (fun s => (df s).deriv) t 0
  rwa [show f 0 = inner ℝ x (B x) by simp [f,start]] at h

theorem slow (x : E) (t : ℝ) : ‖L (path L x t)‖ ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  exact (e.controls _).trans ((e.conserved x t).le.trans (e.weight.le x))

theorem growth (x : E) (t : ℝ) : ‖path L x t‖ ≤ (1+|t|)*‖x‖ := by
  have b := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (speed L x s).hasDerivWithinAt) (fun s _ => e.slow x s)
    (convex_univ (𝕜 := ℝ)) (Set.mem_univ 0) (Set.mem_univ t)
  rw [start,sub_zero,Real.norm_eq_abs] at b
  linarith [norm_sub_norm_le (path L x t) x]

end Energy
end ClockFlow.Balance
