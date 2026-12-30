import ModularTime.LineMinimum

noncomputable section
namespace ModularTime.HiddenLine
open Set Real Filter
open scoped InnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {K X S : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- Degree-three data on the real span of the first vectors, in the
rank-one case. One choice of oriented factors is used in every model. -/
structure Table (X K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℝ K] where
  g : K
  unit : ‖g‖ = 1
  A : X → K →L[ℝ] K
  b : X → K
  nz : ∀ t, b t ≠ 0
  defect : ∀ t x, ⟪x,A t x⟫_ℝ = ‖A t x‖^2 + ⟪b t,x⟫_ℝ^2
  input : ∀ t, ⟪b t,g⟫_ℝ = 0
  clear : ∀ t, ⟪b t,A t g⟫_ℝ = 0

def Table.v (D : Table X K) (t : X) := D.A t D.g

/-- Realification of a complex orthogonal projection model with the
given compression. J acts by multiplication by i. -/
structure Realization (D : Table X K) (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] where
  W : K →ₗᵢ[ℝ] H
  J : H ≃ₗᵢ[ℝ] H
  square : ∀ v, J (J v) = -v
  miss : ∀ x, ⟪J (W D.g), W x⟫_ℝ = 0
  P : X → H →L[ℝ] H
  proj : ∀ t x, P t (P t x) = P t x
  sym : ∀ t x y, ⟪P t x,y⟫_ℝ = ⟪x,P t y⟫_ℝ
  complex : ∀ t x, P t (J x) = J (P t x)
  compress : ∀ t x y, ⟪W x,P t (W y)⟫_ℝ = ⟪x,D.A t y⟫_ℝ

variable {D : Table X K}

namespace Realization

variable (R : Realization D H)

def leak (t : X) (x : K) := R.P t (R.W x) - R.W (D.A t x)
def h (t : X) := (‖D.b t‖^2)⁻¹ • R.leak t (D.b t)
def e := R.J (R.W D.g)

theorem perpendicular (t : X) (x y : K) : ⟪R.W x,R.leak t y⟫_ℝ = 0 := by
  rw [leak,inner_sub_right,R.compress,R.W.inner_map_map,sub_self]

theorem hidden (t : X) (x : K) : ⟪R.W x,R.h t⟫_ℝ = 0 := by
  rw [h,real_inner_smul_right,R.perpendicular,mul_zero]

theorem size (t : X) (x : K) : ‖R.leak t x‖^2 = ⟪D.b t,x⟫_ℝ^2 := by
  have z : ‖R.P t (R.W x)‖^2 = ⟪x,D.A t x⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq,R.sym,R.proj,R.compress]
  have p : ⟪R.P t (R.W x),R.W (D.A t x)⟫_ℝ = ‖D.A t x‖^2 := by
    rw [real_inner_comm,R.compress,real_inner_self_eq_norm_sq]
  rw [leak,norm_sub_sq_real,p,R.W.norm_map,z,D.defect]
  ring

theorem normalized (t : X) : ‖R.h t‖ = 1 := by
  have m := norm_pos_iff.mpr (D.nz t)
  have y := R.size t (D.b t)
  rw [real_inner_self_eq_norm_sq] at y
  have w := (sq_eq_sq₀ (norm_nonneg _) (sq_nonneg _)).mp y
  rw [h,norm_smul,Real.norm_of_nonneg (by positivity),w,inv_mul_cancel₀ (by positivity)]

theorem row (t : X) (x : K) : R.leak t x = ⟪D.b t,x⟫_ℝ • R.h t := by
  let a := ⟪D.b t,x⟫_ℝ * (‖D.b t‖^2)⁻¹
  have q : ⟪D.b t,x - a • D.b t⟫_ℝ = 0 := by
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
      show a = _ from rfl]
    have ne := norm_ne_zero_iff.mpr (D.nz t)
    unfold a
    field_simp
    ring
  have l := R.size t (x-a • D.b t)
  rw [q,zero_pow (by decide : 2 ≠ 0),sq_eq_zero_iff,norm_eq_zero] at l
  rw [h,smul_smul]
  apply sub_eq_zero.mp
  rw [← show R.leak t (x-a • D.b t) = R.leak t x - a • R.leak t (D.b t) by
    simp only [leak,map_sub,map_smul,smul_sub]; abel]
  exact l

theorem project (t : X) (x : K) :
    R.P t (R.W x) = R.W (D.A t x) + ⟪D.b t,x⟫_ℝ • R.h t := by
  rw [← R.row,leak,add_sub_cancel]

theorem prepares (t : X) : R.P t (R.W D.g) = R.W (D.v t) := by
  rw [R.project,D.input,zero_smul,add_zero]
  rfl

theorem imaginary (t : X) (x : K) :
    ⟪R.J (R.W (D.v t)),R.W x⟫_ℝ = ⟪R.e,R.h t⟫_ℝ * ⟪D.b t,x⟫_ℝ := by
  rw [← R.prepares,← R.complex,R.sym,R.project,inner_add_right,R.miss,
      real_inner_smul_right,zero_add,mul_comm]
  rfl

end Realization

end ModularTime.HiddenLine

