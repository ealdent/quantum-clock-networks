import GowdySingleTape

/-! # Coherent comparison with the scalar product model -/
noncomputable section
namespace ADM.Gowdy.Single
open Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 1600

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
attribute [local instance] InnerProductSpace.complexToReal
variable {A J : Type} [Fintype A] [Fintype J]

/-- Overlap of the actual and target instruments on their outcome register. -/
def overlap (B : Instrument A E) (p : Model A) : E →L[ℂ] E :=
  ∑ i, p.amp i • B.branch i

theorem overlap_apply (B : Instrument A E) (p : Model A) (x : E) :
    overlap B p x = ∑ i, p.amp i • B.branch i x := by
  simp only [overlap,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply]

theorem overlap_symm {B : Instrument A E} (hB : B.Symmetric) (p : Model A) (x y : E) :
    ⟪overlap B p x,y⟫_ℝ = ⟪x,overlap B p y⟫_ℝ := by
  have h (i : A) : ⟪B.branch i x,y⟫_ℝ = ⟪x,B.branch i y⟫_ℝ :=
    congrArg Complex.re (hB i x y)
  simp only [overlap_apply,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,h]

theorem overlap_contraction (B : Instrument A E) (p : Model A) (x : E) :
    ‖overlap B p x‖ ≤ ‖x‖ := by
  rw [overlap_apply]
  refine (norm_sum_le _ _).trans ?_
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |p.amp i|)
    (fun i => ‖B.branch i x‖)
  simp only [sq_abs,p.unit,B.unit,one_mul] at h
  simp only [norm_smul,Real.norm_eq_abs]
  nlinarith only [h,norm_nonneg x]

theorem err_eq (B : Instrument A E) (p : Model A) (x : E) :
    err B p x = 2 * (‖x‖^2 - ⟪overlap B p x,x⟫_ℝ) := by
  simp only [err,norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
    mul_pow,sq_abs,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_mul,
    ←Finset.mul_sum,B.unit,p.unit,overlap_apply,sum_inner,real_inner_smul_left]
  ring

theorem overlap_power (B : Instrument A E) (p : Model A) (n : ℕ) (x : E) :
    overlap (shots B n) (iid p n) x = (overlap B p ^ n) x := by
  induction n generalizing x with
  | zero =>
    simp only [overlap_apply,Fintype.sum_unique,iid,shots,scalarChain,chain,
      one_smul,pow_zero,ContinuousLinearMap.one_apply]
  | succ n ih =>
    rw [overlap_apply,sum_tape n,pow_succ,ContinuousLinearMap.mul_apply,overlap_apply,map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [iid,shots,scalar_cons,chain_cons,mul_smul,←Finset.smul_sum]
    rw [ContinuousLinearMap.map_smul_of_tower,←ih,overlap_apply]
    rfl

#print axioms overlap_power
#print axioms err_eq
#print axioms overlap_contraction

end ADM.Gowdy.Single
