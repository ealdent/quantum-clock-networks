import ModularTime.MeasuredTurn

noncomputable section
namespace ModularTime.SpectrumTest
open MeasureTheory Set Real Filter
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {μ : Measure ℝ} [IsFiniteMeasure μ]

namespace Device
variable (A : Device H)

abbrev Triple := ℂ × ℂ × ℂ

def vector (x : Triple) := x.1 • A.g + x.2.1 • A.axis 0 + x.2.2 • A.axis (1/2)

def turn (t : ℝ) (x : Triple) : Triple :=
  (x.1,x.2.1*cos (π*t) - x.2.2*sin (π*t),x.2.1*sin (π*t)+x.2.2*cos (π*t))

def choose (b : Bool) (x : Triple) : Triple :=
  let a := (x.1 + x.2.1) / 2
  if b then (a,a,0) else (x.1-a,x.2.1-a,x.2.2)

theorem input : A.vector (1,0,0) = A.g := by simp [vector]

theorem base : A.v = (1/2:ℂ) • (A.g + A.axis 0) := by
  rw [axis,A.origin]
  module

theorem first : A.P (A.axis 0) = A.v := by
  rw [axis,A.origin,map_sub,map_smul,A.same]
  change (2:ℂ) • A.v - A.v = A.v
  module

variable {A}

theorem Ideal.second (k : A.Ideal) : A.P (A.axis (1/2)) = 0 := by
  have h : target (1/2) = 1/2 := by
    rw [target,show π*(1/2) = π/2 by ring,cos_pi_div_two]
    ring
  rw [axis,map_sub,map_smul,k.seed _ (by constructor <;> norm_num),h,Complex.ofReal_div,
    Complex.ofReal_one,Complex.ofReal_ofNat]
  change (2:ℂ) • (1/2:ℂ) • A.v - A.v = 0
  module

theorem Ideal.travel (k : A.Ideal) (t : ℝ) (x : Triple) :
    A.U t (A.vector x) = A.vector (turn t x) := by
  simp only [turn,vector,map_smul,map_add,A.steady,(k.rotation t).1,(k.rotation t).2]
  module

theorem Ideal.answer (k : A.Ideal) (b : Bool) (x : Triple) :
    A.leg b (A.vector x) = A.vector (choose b x) := by
  have h : A.P A.g = (1/2:ℂ) • (A.g + A.axis 0) := A.base
  cases b <;> simp only [leg,choose,if_true,Bool.false_eq_true,if_false,vector,
    map_add,map_smul,A.first,k.second,h,A.base] <;> module

theorem Ideal.isometry (k : A.Ideal) (x : Triple) :
    ‖A.vector x‖^2 = ‖x.1‖^2 + ‖x.2.1‖^2 + ‖x.2.2‖^2 := by
  have diag (t : ℝ) : ⟪A.axis t,A.axis t⟫_ℂ = 1 := by simp [k.circle]
  have r : ⟪A.axis 0,A.axis (1/2)⟫_ℂ = 0 := by rw [k.quarter,mul_zero,sin_zero,Complex.ofReal_zero]
  have s : ⟪A.axis (1/2),A.axis 0⟫_ℂ = 0 := by rw [← inner_conj_symm,r,map_zero]
  have d : ⟪A.g,A.g⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K,A.unit]; norm_num
  have e : ⟪A.vector x,A.vector x⟫_ℂ =
      ⟪x.1,x.1⟫_ℂ + ⟪x.2.1,x.2.1⟫_ℂ + ⟪x.2.2,x.2.2⟫_ℂ := by
    simp only [vector,inner_add_left,inner_add_right,inner_smul_left,
      inner_smul_right,k.orthogonal,k.orthogonal',diag,r,s,d,RCLike.inner_apply]
    ring
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),e,map_add,map_add,
     inner_self_eq_norm_sq,inner_self_eq_norm_sq,inner_self_eq_norm_sq]

end Device

end ModularTime.SpectrumTest

