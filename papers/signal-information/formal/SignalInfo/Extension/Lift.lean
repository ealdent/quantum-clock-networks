import SignalInfo.Extension.OperatorOptimum

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

open scoped InnerProductSpace
open ContinuousLinearMap
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {m : ℕ} (b : HilbertBasis ℕ ℂ H)

def liftM (M : CMat (Fin m)) : H →L[ℂ] H :=
  ∑ i, ∑ j, M i j • (innerSL ℂ (b j)).smulRight (b i)

omit [CompleteSpace H] in
theorem liftApply (M : CMat (Fin m)) (x : H) :
    liftM b M x = ∑ i, ∑ j, (M i j * ⟪b j,x⟫_ℂ) • b i := by
  simp only [liftM,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply,innerSL_apply,smul_smul]

omit [CompleteSpace H] in
theorem liftAt (M : CMat (Fin m)) (a : Fin m) :
    liftM b M (b a) = ∑ i, M i a • b i := by
  simp [liftApply,orthonormal_iff_ite.mp b.orthonormal,Fin.val_inj]

def liftHom (m : ℕ) : CMat (Fin m) →⋆ₙₐ[ℂ] (H →L[ℂ] H) where
  toFun := liftM b
  map_zero' := by simp [liftM]
  map_add' := by intro A B; simp [liftM,add_smul,sum_add_distrib]
  map_smul' := by intro z A; simp [liftM,Finset.smul_sum,smul_smul]
  map_mul' := by
    intro A B
    ext x
    rw [ContinuousLinearMap.mul_apply,liftApply b (A*B),liftApply b B]
    simp only [Matrix.mul_apply,Finset.sum_mul,Finset.sum_smul,map_sum,map_smul,liftAt,
      Finset.smul_sum,smul_smul]
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring_nf
  map_star' := by
    intro A
    ext x
    apply ext_inner_left ℂ
    intro y
    rw [star_eq_adjoint,adjoint_inner_right,liftApply,liftApply]
    simp only [star_eq_conjTranspose,conjTranspose_apply,Complex.star_def,inner_sum,
      inner_smul_right,sum_inner,inner_smul_left,map_mul,inner_conj_symm]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

def cornerOp (A : H →L[ℂ] H) (m : ℕ) := sectionOf A (fun i : Fin m => b i)
def projOp (m : ℕ) := liftHom b m 1

theorem projOpAt (m : ℕ) (x : H) : projOp b m x = projN b m x := by
  change liftM b (1 : CMat (Fin m)) x = _
  simp [liftApply,projN,Matrix.one_apply]

theorem projBasis (m i : ℕ) :
    projOp b m (b i) = if i < m then b i else 0 := by
  by_cases h : i < m
  · rw [if_pos h]
    change liftM b (1 : CMat (Fin m)) (b (⟨i,h⟩ : Fin m)) = _
    rw [liftAt b _ (⟨i,h⟩ : Fin m)]
    simp [Matrix.one_apply]
  rw [if_neg h,projOpAt]
  have t (j : Fin m) : j.val ≠ i := fun e => h (e ▸ j.isLt)
  simp [projN,orthonormal_iff_ite.mp b.orthonormal,t]

theorem liftCorner (A : H →L[ℂ] H) (m : ℕ) :
    liftHom b m (cornerOp b A m) = projOp b m * A * projOp b m := by
  ext x
  change liftM b (cornerOp b A m) x = _
  simp only [ContinuousLinearMap.mul_apply,projOpAt,projN,map_sum,map_smul,
    Finset.smul_sum,smul_smul,liftApply,cornerOp,sectionOf,of_apply]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [mul_comm]

end SignalRead.Extension
