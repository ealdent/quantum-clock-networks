import ModularTime.AllLengths

noncomputable section
namespace ModularTime.Three
open Set Complex
open scoped ComplexConjugate InnerProductSpace
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] {J : Type*}
local instance realH : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
local instance realK : InnerProductSpace ℝ K := InnerProductSpace.rclikeToReal ℂ K

theorem imaginary (g x : H) : ⟪x,I • g⟫_ℝ = (⟪g,x⟫_ℂ).im := by
  rw [real_inner_comm,real_inner_eq_re_inner ℂ,inner_smul_left,conj_I,neg_mul]
  change (-(I * ⟪g,x⟫_ℂ)).re = _
  rw [neg_re,I_mul_re,neg_neg]

/-- A Hilbert space with ordinary yes/no questions. The skip label
is counted as a setting to handle all the shorter words. -/
structure Questions (J H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  g : H
  unit : ‖g‖ = 1
  P : J → H →L[ℂ] H
  square : ∀ i x, P i (P i x) = P i x
  sym : ∀ i x y, ⟪P i x,y⟫_ℂ = ⟪x,P i y⟫_ℂ

namespace Questions
variable (A : Questions J H)

def lab : Lab J H where
  g := A.g
  P i := (A.P i).restrictScalars ℝ
  square := A.square
  sym i x y := by
    simp only [ContinuousLinearMap.coe_restrictScalars',real_inner_eq_re_inner ℂ,A.sym]

theorem diag (i : J) : ⟪A.lab.v i,I • A.g⟫_ℝ = 0 := by
  rw [imaginary]
  change (⟪A.g,A.P i A.g⟫_ℂ).im = 0
  rw [← A.sym,← A.square i A.g,A.sym,inner_self_eq_norm_sq_to_K]
  simp [sq]

theorem anti (i j : J) :
    ⟪A.lab.row i j,I • A.g⟫_ℝ + ⟪A.lab.row j i,I • A.g⟫_ℝ = 0 := by
  rw [imaginary,imaginary]
  change (⟪A.g,A.P i (A.P j A.g)⟫_ℂ).im + (⟪A.g,A.P j (A.P i A.g)⟫_ℂ).im = 0
  rw [← A.sym,← A.sym j A.g,← inner_conj_symm (A.P i A.g) (A.P j A.g)]
  rw [conj_im,neg_add_cancel]

def amp (l : List (J × Bool)) := ⟪A.g,run A.lab l⟫_ℂ

end Questions
end ModularTime.Three
