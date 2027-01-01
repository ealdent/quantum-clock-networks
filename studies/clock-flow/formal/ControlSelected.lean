import ClockFlow.ControlChannel

/-! Criterion for a reversible channel to occur in any
finite menu invariant under all changes of coordinates fixing the data.
The criterion is on the implementing matrix itself. -/
noncomputable section
namespace ClockFlow.Conserving
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {U V Q : Operator I} {K X : Type*} {D : K → Operator I}

def selectable (D : K → Operator I) (f : Operator I → Operator I) :=
  ∃ S : Set (Operator I → Operator I), S.Finite ∧ f ∈ S ∧
    ∀ V, allowed D V → ∀ g ∈ S, (fun X => channel V (g (channel Vᴴ X))) ∈ S

theorem branch_iff {f : Operator I → Operator I} :
    selectable D f ↔ ∀ V, allowed D V → ∀ X, channel V (f X) = f (channel V X) := by
  constructor
  · rintro ⟨S,b,p,h⟩ V a
    exact equivariant (F:=transport D) b h a p
  intro h
  refine ⟨{f},Set.finite_singleton _,rfl,?_⟩
  intro V a g b
  have k : g=f := b
  apply Set.mem_singleton_iff.mpr
  funext X
  rw [k,h V a,← compose,after a.1]
  simp [channel]

theorem pass_power {z : ℂ} (h : U*V=z • (V*U)) (n : ℕ) :
    U^n*V=z^n • (V*U^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ',Matrix.mul_assoc,ih,Matrix.mul_smul,
      ← Matrix.mul_assoc,h,Matrix.smul_mul,smul_smul,mul_comm (z^n),Matrix.mul_assoc]

theorem matrix_criterion [Nonempty I] (v : V ∈ unitary (Operator I)) :
    selectable D (channel V) ↔ ∀ U, allowed D U → Commute U V := by
  rw [branch_iff]
  constructor
  · intro h U a
    obtain ⟨R,b,p⟩ := a.roots (Fintype.card I) Fintype.card_pos
    obtain ⟨_,g,e⟩ := phase_order b.1 v (h R b)
    have y := pass_power g (Fintype.card I)
    rw [e,one_smul,p] at y
    exact y
  intro h U a X
  rw [← compose,← compose,(h U a).eq]

end ClockFlow.Conserving
