import ModularTime.ClockPlane

noncomputable section
namespace ModularTime.SpectrumTest
open MeasureTheory Set Real Filter
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {μ : Measure ℝ} [IsFiniteMeasure μ]

namespace Device
variable (A : Device H)

def rest (t : ℝ) :=
  A.axis t - ((cos (π*t) : ℂ) • A.axis 0 + (sin (π*t) : ℂ) • A.axis (1/2))

variable {A}

theorem Ideal.origin (k : A.Ideal) (s : ℝ) :
    ⟪A.axis s,A.axis 0⟫_ℂ = (cos (π*s) : ℂ) := by
  rw [k.circle,zero_sub,mul_neg,cos_neg]

theorem Ideal.quarter (k : A.Ideal) (s : ℝ) :
    ⟪A.axis s,A.axis (1/2)⟫_ℂ = (sin (π*s) : ℂ) := by
  rw [k.circle,mul_sub,show π*(1/2) = π/2 by ring,Real.cos_pi_div_two_sub]

theorem Ideal.annihilate (k : A.Ideal) (s t : ℝ) : ⟪A.axis s,A.rest t⟫_ℂ = 0 := by
  rw [rest,inner_sub_right,inner_add_right,inner_smul_right,inner_smul_right,
    k.circle,k.origin,k.quarter,mul_sub,cos_sub,Complex.ofReal_add,
    Complex.ofReal_mul,Complex.ofReal_mul,sub_self]

theorem Ideal.motion (k : A.Ideal) (t : ℝ) :
    A.axis t = (cos (π*t) : ℂ) • A.axis 0 + (sin (π*t) : ℂ) • A.axis (1/2) := by
  have v : ⟪A.rest t,A.rest t⟫_ℂ = 0 := by
    conv_lhs => lhs; rw [rest]
    rw [inner_sub_left,inner_add_left,inner_smul_left,inner_smul_left,
      k.annihilate,k.annihilate,k.annihilate,mul_zero,mul_zero,add_zero,sub_zero]
  rw [inner_self_eq_zero] at v
  exact sub_eq_zero.mp v

theorem Ideal.rotation (k : A.Ideal) (t : ℝ) :
    A.U t (A.axis 0) = (cos (π*t) : ℂ) • A.axis 0 + (sin (π*t) : ℂ) • A.axis (1/2) ∧
    A.U t (A.axis (1/2)) = (-sin (π*t) : ℂ) • A.axis 0 + (cos (π*t) : ℂ) • A.axis (1/2) := by
  constructor
  · rw [A.translate,add_zero,k.motion]
  rw [A.translate,k.motion,mul_add,show π*(1/2)=π/2 by ring,cos_add,sin_add,cos_pi_div_two,
    sin_pi_div_two,mul_zero,mul_one,mul_zero,mul_one,zero_sub,zero_add,Complex.ofReal_neg]

end Device

end ModularTime.SpectrumTest

