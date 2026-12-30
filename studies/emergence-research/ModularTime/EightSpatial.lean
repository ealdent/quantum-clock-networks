import ModularTime.EightSupport
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
namespace ModularTime.Undated
open Real

open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def spatialScore (x y z d e f : H) :=
  ⟪x,d⟫_ℝ + ⟪z,d⟫_ℝ - ⟪y,d⟫_ℝ +
   ((⟪x,e⟫_ℝ + ⟪y,e⟫_ℝ) + (⟪z,f⟫_ℝ + ⟪y,f⟫_ℝ)) - k*⟪x,z⟫_ℝ

def miss (w v : H) : ℝ := ⟪k • w - v, k • w - v⟫_ℝ

private lemma rewriteMiss (w v : H) (hv : ⟪v,v⟫_ℝ = 1) :
    miss w v = k^2 * ⟪w,w⟫_ℝ + 1 - 2*k*⟪w,v⟫_ℝ := by
  simp only [miss, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, hv, real_inner_comm w v]
  ring

theorem tight {x y z d e f : H}
    (a : ⟪x,x⟫_ℝ = 1) (b : ⟪y,y⟫_ℝ = 1) (c : ⟪z,z⟫_ℝ = 1)
    (hd : ⟪d,d⟫_ℝ = 1) (he : ⟪e,e⟫_ℝ = 1) (hf : ⟪f,f⟫_ℝ = 1) :
    2*k*(127*√3/48 - spatialScore x y z d e f) =
      miss (x+z-y) d + miss (x+y) e + miss (z+y) f := by
  rw [rewriteMiss _ _ hd, rewriteMiss _ _ he, rewriteMiss _ _ hf]
  simp only [spatialScore, inner_add_left, inner_sub_left, inner_add_right, inner_sub_right,
    a, b, c, real_inner_comm x y, real_inner_comm x z, real_inner_comm y z]
  unfold k
  linear_combination (1 : ℝ) * Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)

theorem upper {x y z d e f : H}
    (a : ⟪x,x⟫_ℝ = 1) (b : ⟪y,y⟫_ℝ = 1) (c : ⟪z,z⟫_ℝ = 1)
    (hd : ⟪d,d⟫_ℝ = 1) (he : ⟪e,e⟫_ℝ = 1) (hf : ⟪f,f⟫_ℝ = 1) :
    spatialScore x y z d e f ≤ 127*√3/48 := by
  apply sub_nonneg.mp
  refine nonneg_of_mul_nonneg_right ?_ (mul_pos (by norm_num : (0:ℝ) < 2) k_pos)
  rw [tight a b c hd he hf]
  exact add_nonneg (add_nonneg real_inner_self_nonneg real_inner_self_nonneg)
    real_inner_self_nonneg

end ModularTime.Undated

