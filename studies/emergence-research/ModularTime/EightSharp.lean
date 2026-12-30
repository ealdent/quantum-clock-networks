import ModularTime.EightSpatial

noncomputable section
namespace ModularTime.Undated
open Real

open scoped InnerProductSpace

abbrev PlanePlus := EuclideanSpace ℝ (Fin 3)

private def p3 (x y z : ℝ) : PlanePlus := WithLp.toLp 2 ![x,y,z]

private lemma dot3 (a b c d e f : ℝ) :
    ⟪p3 a b c,p3 d e f⟫_ℝ = a*d+b*e+c*f := by
  simp [p3, PiLp.inner_apply, Fin.sum_univ_three]
  ring

private lemma coords : ∃ x y z : PlanePlus,
    ⟪x,x⟫_ℝ = 1 ∧ ⟪y,y⟫_ℝ = 1 ∧ ⟪z,z⟫_ℝ = 1 ∧
    ⟪x,z⟫_ℝ = 1/18 ∧ ⟪x,y⟫_ℝ = 5/27 ∧ ⟪y,z⟫_ℝ = 5/27 := by
  refine ⟨p3 (√19/6) (√17/6) 0, p3 (10*√19/171) 0 (√(1439/1539)),
    p3 (√19/6) (-(√17/6)) 0, ?_⟩
  have a := Real.sq_sqrt (show (0:ℝ) ≤ 19 by norm_num)
  have b := Real.sq_sqrt (show (0:ℝ) ≤ 17 by norm_num)
  have c := Real.sq_sqrt (show (0:ℝ) ≤ 1439/1539 by norm_num)
  simp only [dot3]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

private lemma unit {v : PlanePlus} (h : ⟪v,v⟫_ℝ = 64/27) : ⟪k • v,k • v⟫_ℝ = 1 := by
  rw [real_inner_smul_left,real_inner_smul_right,h, ← mul_assoc,← sq,k_sq]
  norm_num

theorem spatialSharp : ∃ x y z d e f : PlanePlus,
    ⟪x,x⟫_ℝ = 1 ∧ ⟪y,y⟫_ℝ = 1 ∧ ⟪z,z⟫_ℝ = 1 ∧
    ⟪d,d⟫_ℝ = 1 ∧ ⟪e,e⟫_ℝ = 1 ∧ ⟪f,f⟫_ℝ = 1 ∧
    spatialScore x y z d e f = 7*k + √3/48 := by
  obtain ⟨x,y,z,a,b,c,xz,xy,yz⟩ := coords
  have d : ⟪k • (x+z-y), k • (x+z-y)⟫_ℝ = 1 := by
    apply unit
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      real_inner_comm x y, real_inner_comm x z, real_inner_comm y z,a,b,c,xz,xy,yz]
    norm_num
  have e : ⟪k • (x+y), k • (x+y)⟫_ℝ = 1 := by
    apply unit
    rw [inner_add_left,inner_add_right,inner_add_right,a,b,real_inner_comm x y,xy]
    norm_num
  have f : ⟪k • (z+y), k • (z+y)⟫_ℝ = 1 := by
    apply unit
    rw [inner_add_left,inner_add_right,inner_add_right,c,b,real_inner_comm y z,yz]
    norm_num
  refine ⟨x,y,z,_,_,_,a,b,c,d,e,f,?_⟩
  have h := tight a b c d e f
  simp only [miss,sub_self,inner_zero_left,add_zero] at h
  have q := (mul_eq_zero.mp h).resolve_left (mul_pos (by norm_num) k_pos).ne'
  rw [← sub_eq_zero.mp q]
  unfold k
  ring

end ModularTime.Undated

