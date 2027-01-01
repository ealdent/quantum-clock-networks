import ClockFlow.RayOrbit

/-! Arbitrary continuous rephasings on the concrete coordinate embedding.
Fixing a vector in the common ray instead of its density does not help. -/
noncomputable section
namespace ClockFlow.PhaseOrbit
open Static Finset
open scoped ComplexConjugate
variable {I A B : Type*} [Fintype I] [Fintype A] [Fintype B]
    [DecidableEq I] [DecidableEq A] [DecidableEq B]

theorem relative (a b : ℝ) : phase (a-b) = phase a * conj (phase b) := by
  simp only [phase,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,
    ← Complex.exp_add,Complex.ofReal_sub]
  congr 1
  ring

def Basis.inPhase (T : Basis I A B) (θ : I → ℝ) : Basis I A B :=
  T.shift (phase ∘ θ) (fun _ => Complex.norm_exp_ofReal_mul_I _)

variable (T : Basis I A B)

omit [DecidableEq I] in
theorem Basis.inPhase_unit (p : A × A) (x : Cell I) (θ : I → ℝ) :
    (T.inPhase θ).v p x = T.v p x * phase (θ x.1-θ x.2) := by
  rw [Basis.v,Basis.v,sum_mul,relative]
  refine sum_congr rfl fun k _ => ?_
  simp only [Basis.inPhase,Basis.shift,map_mul,starRingEnd_self_apply,Function.comp_apply]
  ring

omit [DecidableEq I] in
theorem Basis.inPhase_panel (θ : I → ℝ) :
    (T.inPhase θ).panel = turn T.panel θ := by
  funext u v
  rw [turn,Basis.panel,Basis.panel,div_mul_eq_mul_div,sum_mul]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  rw [T.inPhase_unit,T.inPhase_unit,map_mul,weight,
    show ∀ a b c d : ℝ, a-b-c+d=(a-b)-(c-d) by intros; ring,relative (θ u.1-θ u.2) (θ v.1-θ v.2)]
  ring

def cancelAt (i : I) (θ : I → ℝ) (j : I) := θ j - θ i

omit [Fintype I] [DecidableEq I] in
theorem vector_fixed (i : I) (θ : I → ℝ) :
    phase (cancelAt i θ i) = 1 ∧
    (∀ X : I → I → ℂ, turnOp X (cancelAt i θ) = turnOp X θ) ∧
    (∀ P : Panel I, turn P (cancelAt i θ) = turn P θ) := by
  refine ⟨by simp [cancelAt,phase],?_,?_⟩
  · intro X
    funext j k
    simp only [turnOp,cancelAt,sub_sub_sub_cancel_right]
  · intro P
    funext u v
    unfold turn weight cancelAt
    congr 2
    ring

end ClockFlow.PhaseOrbit
