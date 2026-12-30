import GowdySingleDesign

/-! # The single finite POVM on the physical Hilbert space -/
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

namespace Instrument
variable [CompleteSpace E] (B : Instrument A E)

def effect (i : A) : E →L[ℂ] E :=
  ContinuousLinearMap.adjoint (B.branch i) * B.branch i

theorem effect_inner (i : A) (x y : E) :
    ⟪B.effect i x,y⟫_ℂ = ⟪B.branch i x,B.branch i y⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_left _ _ _

theorem effect_symmetric (i : A) (x y : E) :
    ⟪B.effect i x,y⟫_ℂ = ⟪x,B.effect i y⟫_ℂ := by
  rw [effect_inner,effect,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.adjoint_inner_right]

theorem effect_born (i : A) (x : E) :
    ⟪x,B.effect i x⟫_ℂ = (B.born x i:ℂ) := by
  rw [← B.effect_symmetric,effect_inner,inner_self_eq_norm_sq_to_K,born]
  simp

omit [CompleteSpace E] in
theorem effect_bounds (i : A) (x : E) : 0 ≤ B.born x i ∧ B.born x i ≤ ‖x‖^2 := by
  refine ⟨sq_nonneg _,?_⟩
  rw [← B.unit x]
  exact Finset.single_le_sum (f:=fun j => ‖B.branch j x‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ _)

/-- Exact normalization of the full outcome operators. In particular one
can evaluate a single POVM with no state-update postulate for the readout. -/
theorem effect_sum : ∑ i, B.effect i = 1 := by
  ext1 x
  apply ext_inner_right ℝ
  intro y
  have h (i : A) : ⟪B.effect i x,y⟫_ℝ = ⟪B.branch i x,B.branch i y⟫_ℝ :=
    congrArg Complex.re (B.effect_inner i x y)
  rw [ContinuousLinearMap.sum_apply,sum_inner,ContinuousLinearMap.one_apply]
  simp only [h]
  have he := B.unit (x+y)
  simp only [map_add,norm_add_sq_real,Finset.sum_add_distrib,←Finset.mul_sum,B.unit] at he
  linarith only [he]

theorem effect_mass (F : Finset A) (x : E) :
    ⟪x,(∑ i ∈ F, B.effect i) x⟫_ℂ = (B.mass x F:ℂ) := by
  rw [ContinuousLinearMap.sum_apply,inner_sum,mass,Complex.ofReal_sum]
  simp only [effect_born]

end Instrument

#print axioms Instrument.effect_sum
#print axioms Instrument.effect_mass
#print axioms Instrument.effect_bounds

end ADM.Gowdy.Single
