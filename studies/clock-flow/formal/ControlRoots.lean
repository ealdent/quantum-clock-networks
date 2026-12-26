import ClockFlow.ControlArc
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Fintype.Perm

/-! The full set allowed by simultaneous linear conservation laws
has roots of every positive order within that same set. -/
noncomputable section
namespace ClockFlow.Conserving
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {U Q : Operator I}

variable {K : Type*} {D : K → Operator I}

def allowed (D : K → Operator I) (U : Operator I) :=
  U ∈ unitary (Operator I) ∧ ∀ k, Commute U (D k)

theorem idle (D : K → Operator I) : allowed D 1 :=
  ⟨(unitary _).one_mem,fun _ => Commute.one_left _⟩

theorem allowed.mul {V : Operator I} (a : allowed D U) (b : allowed D V) :
    allowed D (U*V) :=
  ⟨(unitary _).mul_mem a.1 b.1,fun k => (a.2 k).mul_left (b.2 k)⟩

theorem allowed.adj (a : allowed D U) : allowed D Uᴴ := by
  obtain ⟨p,q⟩ := unitary.mem_iff.mp a.1
  have h : Uᴴ ∈ unitary (Operator I) := by
    change star U ∈ unitary (Operator I)
    rw [unitary.mem_iff,star_star]
    exact ⟨q,p⟩
  exact ⟨h,fun k => adjoint_commutes a.1 (a.2 k)⟩

theorem allowed.arc (a : allowed D U) (t : ℝ) : allowed D (setting U t) :=
  ⟨setting_valid a.1 t,fun k => calculus_commutes a.1 (a.2 k) _⟩

theorem split_phase (n : ℕ) (h : 0<n) (z : ℂ) :
    phase (1/n) z ^ n = phase 1 z := by
  have q : (n:ℂ)≠0 := by exact_mod_cast h.ne'
  rw [phase,phase,← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

theorem allowed.roots (a : allowed D U) (n : ℕ) (b : 0<n) :
    ∃ V, allowed D V ∧ V^n=U := by
  refine ⟨_,a.arc (1/n),?_⟩
  rw [setting,← cfc_pow (ha:=isStarNormal_of_mem_unitary a.1) _ _ U (U.finite_spectrum.continuousOn _),
    show (fun z => phase (1/n) z ^ n) = phase 1 from funext (split_phase n b)]
  exact setting_end a.1

end ClockFlow.Conserving
