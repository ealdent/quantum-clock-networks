import SliceContinuousWeighted
import SliceContinuousGeometryBase

/-! # A positive decomposition of the tilted metric defect -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace ContinuousMeter
open Pair
variable {Ω E : Type} [TopologicalSpace Ω] [CompactSpace Ω] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] (D : Readout Ω E)
  {f g : C(Ω,ℝ)} {a b L ε : ℝ}

/-- A first-order defect in disguise. No operator inverse enters this identity. -/
theorem Readout.weighted_eq (f h : C(Ω,ℝ)) :
    D.weighted f h = D.defect f (h*f) - D.defect f h * D.avg f := by
  rw [Readout.weighted,Readout.defect,Readout.defect,sub_mul,mul_assoc f]
  abel

theorem Readout.defect_sub (f h k : C(Ω,ℝ)) :
    D.defect f (h-k) = D.defect f h - D.defect f k := by
  simp only [Readout.defect,map_sub,mul_sub]
  abel

theorem Readout.defect_one (f : C(Ω,ℝ)) : D.defect f 1 = 0 := by
  rw [Readout.defect,mul_one,D.one,mul_one,sub_self]

variable (r : Tilt Ω)

def Tilt.reciprocal (r : Tilt Ω) : C(Ω,ℝ) :=
  ⟨fun ξ => (r.f ξ)⁻¹,r.f.continuous.inv₀ (fun ξ => (r.pos ξ).ne')⟩

omit [CompactSpace Ω] in
theorem Tilt.inv_mul : r.reciprocal * r.f = 1 := by
  ext ξ
  exact inv_mul_cancel₀ (r.pos ξ).ne'

omit [CompactSpace Ω] in
theorem Tilt.formula : r.g = r.reciprocal - r.reciprocal ^ 3 := by
  ext ξ
  rw [r.curve]
  change _ = (r.f ξ)⁻¹ - ((r.f ξ)⁻¹)^3
  have hp := r.pos ξ
  field_simp

omit [CompactSpace Ω] in
theorem Tilt.ge_one (ξ : Ω) : 1 ≤ r.reciprocal ξ :=
  one_le_inv₀ (r.pos ξ) |>.mpr (r.le_one ξ)

omit [CompactSpace Ω] in
theorem Tilt.positive_weight (ξ : Ω) : 0 ≤ (r.reciprocal^3 - r.reciprocal) ξ := by
  change 0 ≤ r.reciprocal ξ ^ 3 - r.reciprocal ξ
  exact sub_nonneg.mpr (le_self_pow₀ (r.ge_one ξ) (by decide))

/-- Telescope the cubic denominator into three nonnegative weights.
The factors on the right have a prescribed order. -/
theorem cubic_identity :
    D.weighted r.f (r.reciprocal ^ 3 - r.reciprocal) * (D.avg r.f)^2 +
    D.weighted r.f (r.reciprocal ^ 2) * D.avg r.f +
    D.weighted r.f r.reciprocal = D.defect r.f r.g * (D.avg r.f)^3 := by
  have h₃ : r.reciprocal ^ 3 * r.f = r.reciprocal^2 := by
    rw [pow_succ,mul_assoc,r.inv_mul,mul_one]
  have h₂ : r.reciprocal ^ 2 * r.f = r.reciprocal := by
    rw [sq,mul_assoc,r.inv_mul,mul_one]
  rw [D.weighted_sub,r.formula,D.defect_sub]
  simp only [Readout.weighted_eq,h₃,h₂,r.inv_mul,D.defect_one,zero_sub,sub_mul,neg_mul,
    pow_succ (D.avg r.f),pow_zero,one_mul,mul_assoc]
  abel
#print axioms Readout.weighted_eq
#print axioms Readout.defect_sub
#print axioms Readout.defect_one
#print axioms Tilt.inv_mul
#print axioms Tilt.formula
#print axioms Tilt.ge_one
#print axioms Tilt.positive_weight
#print axioms cubic_identity

end ContinuousMeter

end ADM.Slice
