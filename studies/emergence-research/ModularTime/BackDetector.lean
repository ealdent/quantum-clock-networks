import ModularTime.BackCancel

noncomputable section
namespace ModularTime.ReturnTest
open Set Filter Submodule
open scoped InnerProductSpace ComplexConjugate Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

structure Detector (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  g : H
  unit : ⟪g,g⟫_ℂ = 1
  P : ℝ → H →ₗ[ℂ] H
  herm : ∀ t x y, ⟪P t x,y⟫_ℂ = ⟪x,P t y⟫_ℂ
  project : ∀ t x, P t (P t x) = P t x

namespace Detector

variable (A : Detector H)

def run : Word → H →ₗ[ℂ] H
  | [] => LinearMap.id
  | t::w => (run w).comp (A.P t)

def state (w : Word) := A.run w A.g
def amp (w : Word) := ⟪A.g,A.state w⟫_ℂ

@[simp] theorem run_nil (x : H) : A.run [] x = x := rfl
@[simp] theorem run_cons (t) (w : Word) (x : H) : A.run (t::w) x = A.run w (A.P t x) := rfl

theorem run_append (v w : Word) (x : H) : A.run (v++w) x = A.run w (A.run v x) := by
  induction v generalizing x with
  | nil => rfl
  | cons t v ih => simp [ih]

theorem adj (w : Word) (x y : H) : ⟪A.run w x,y⟫_ℂ=⟪x,A.run w.reverse y⟫_ℂ := by
  induction w generalizing x with
  | nil => rfl
  | cons t w ih => simp [run_append,ih,A.herm]

theorem split (b c a : Word) :
    A.amp (join b c a) = ⟪A.state a,A.run c (A.state b)⟫_ℂ := by
  simp only [join,amp,state,run_append,adj]

theorem pair (b a : Word) :
    A.amp (join b [] a) = ⟪A.state a,A.state b⟫_ℂ := A.split b [] a

theorem weighted (b c a : Word) :
    A.amp a * conj (A.amp b) * A.amp (join b c a) =
      ⟪outer (A.state a) A.g,A.run c (outer (A.state b) A.g)⟫_ℂ := by
  rw [split,outer,outer,map_smul,inner_smul_left,inner_smul_right,inner_conj_symm]
  simp only [amp,inner_conj_symm]
  ring

@[simp] theorem zero_amp : A.amp [] = 1 := A.unit

theorem flip (w : Word) : A.amp w.reverse = conj (A.amp w) := by
  rw [amp,amp,state,state,← adj,inner_conj_symm]

theorem duplicate (t : ℝ) (w : Word) : A.amp (t::t::w) = A.amp (t::w) := by
  simp [amp,state,A.project]

theorem repeated (t : ℝ) (n : ℕ) :
    A.amp (List.replicate (n+1) t) = A.amp [t] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.replicate_succ,duplicate,← List.replicate_succ,ih]

theorem positive (t : ℝ) : A.amp [t] = (↑(‖A.P t A.g‖^2) : ℂ) := by
  have h := inner_self_eq_norm_sq_to_K (𝕜:=ℂ) (A.P t A.g)
  rw [A.herm,A.project,RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow] at h
  exact h

theorem no (t : ℝ) (w : Word) : ⟪A.g,A.run w (A.g-A.P t A.g)⟫_ℂ =
    A.amp w - A.amp (t::w) := by simp [amp,state,inner_sub_right]

end Detector

end ModularTime.ReturnTest

