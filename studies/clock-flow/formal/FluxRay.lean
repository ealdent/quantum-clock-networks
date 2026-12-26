import ClockFlow.FluxForm
import Mathlib.Tactic.FieldSimp

/-! Sharp rank-one outcomes, including the unnormalised state left
by a Lüders reading. Zero weight events need no conditional division. -/
noncomputable section
namespace ClockFlow.Flux
open scoped ComplexConjugate
open Finset Matrix
variable {I : Type*} [Fintype I]

def bracket (x y : I → ℂ) := ∑ i, conj (x i) * y i
def beam (d : ℝ) (x : I → ℂ) : Obs I :=
  Matrix.of fun i j => x i * conj (x j) / d
def Ray (P : Obs I) : Prop :=
  ∃ (d : ℝ) (x : I → ℂ), 0 < d ∧ bracket x x = d ∧ P = beam d x
def Pair (P Q : Obs I) := Ray P ∧ Ray Q ∧ P * Q = 0

omit [Fintype I] in
theorem beam_entry (d : ℝ) (x : I → ℂ) (i j : I) :
    beam d x i j = x i * conj (x j) / d := rfl

omit [Fintype I] in
theorem beam_herm (d : ℝ) (x : I → ℂ) : (beam d x).IsHermitian := by
  apply IsHermitian.ext
  intro i j
  rw [beam_entry,beam_entry,← starRingEnd_apply,map_div₀,map_mul,
    Complex.conj_ofReal]
  simp [mul_comm]

theorem Ray.herm {P : Obs I} (h : Ray P) : P.IsHermitian := by
  obtain ⟨d,x,_,_,rfl⟩ := h
  exact beam_herm d x

theorem compose (d f : ℝ) (x y : I → ℂ) (i j : I) :
    (beam d x * beam f y) i j = x i * conj (y j) / (d*f:ℂ) * bracket x y := by
  rw [Matrix.mul_apply,bracket,mul_sum]
  apply sum_congr rfl
  intro k _
  rw [beam_entry,beam_entry]
  simp only [div_eq_mul_inv,_root_.mul_inv_rev]
  ring

theorem orthogonal {x y : I → ℂ} (d f : ℝ) (h : bracket x y = 0) :
    beam d x * beam f y = 0 := by
  ext i j : 1
  rw [compose,h,mul_zero,zero_apply]

theorem Ray.square {P : Obs I} (h : Ray P) : P*P=P := by
  obtain ⟨d,x,b,u,rfl⟩ := h
  have n : (d:ℂ) ≠ 0 := by exact_mod_cast b.ne'
  ext i j : 1
  rw [compose,u,beam_entry]
  field_simp

theorem Ray.trace_one {P : Obs I} (h : Ray P) : P.trace = 1 := by
  obtain ⟨d,x,b,u,rfl⟩ := h
  have n : (d:ℂ) ≠ 0 := by exact_mod_cast b.ne'
  simp only [trace,diag_apply,beam_entry,← sum_div,
    mul_comm (x _) (conj (x _))]
  exact (congrArg (· / (d:ℂ)) u).trans (div_self n)

omit [Fintype I] in
theorem beam_real (d : ℝ) (x : I → ℂ) (i : I) :
    ((beam d x i i).re : ℂ) = beam d x i i := by
  rw [beam_entry,Complex.mul_conj]
  norm_cast

theorem collapse [DecidableEq I] {P : Obs I} (h : Ray P) (p : I → ℝ) :
    P * diagonal (fun i => (p i : ℂ)) * P = weight p P • P := by
  obtain ⟨d,x,_,_,rfl⟩ := h
  ext i j : 1
  rw [Matrix.mul_apply,smul_apply,Complex.real_smul,weight,Complex.ofReal_sum,sum_mul]
  apply sum_congr rfl
  intro k _
  rw [mul_diagonal,Complex.ofReal_mul,beam_real]
  simp only [beam_entry]
  ring

theorem observed [DecidableEq I] (p : I → ℝ) (Φ : Obs I →ₗ[ℝ] Obs I)
    {P : Obs I} (h : Ray P) (Q : Obs I) :
    (trace (Φ (P * diagonal (fun i => (p i : ℂ)) * P) * Q)).re =
    weight p P * observe Φ P Q := by
  rw [collapse h,map_smul,smul_mul_assoc,trace_smul,Complex.real_smul]
  simp [observe]

end ClockFlow.Flux
