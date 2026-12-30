import ModularTime.PencilLift
import ModularTime.ErasedMoments

noncomputable section
namespace ModularTime.Three
open Set Complex
open scoped ComplexConjugate InnerProductSpace
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] {J : Type*}
  [Fintype J] [DecidableEq J] [CompleteSpace H] [CompleteSpace K]
attribute [local instance] realH
variable {A : Questions J H} {B : Questions J K} {e : J}

/-- One parity bit per batch. Through length four it fixes every
ordered experiment under conditions on the reference alone. -/
theorem erased_records
    (visible : ∀ x, (∀ i, ⟪A.lab.v i,x⟫_ℝ = 0) → ∃ c : ℝ, x = c • (I • A.g))
    (active : ∀ i, i ≠ e → ∃ j, Edge A.lab (I • A.g) i j)
    (connected : ∃ r, r ≠ e ∧ ∀ i, i ≠ e →
        Relation.ReflTransGen (Edge A.lab (I • A.g)) r i)
    (pairs : ∀ i j, A.lab.correct (both i j))
    (l : ∀ x, A.P e x = x) (r : ∀ x, B.P e x = x)
    (data : Erased A.lab B.lab) :
    ∃ c : ℝ, |c| ≤ 1 ∧ ∀ t : List (J × Bool),
      ‖run A.lab t‖^2 = ‖run B.lab t‖^2 ∧ B.amp t = mix c (A.amp t) := by
  have R : Rich A.lab (I • A.g) e := ⟨visible,A.anti,active,connected⟩
  have d : Resolved A.lab B.lab :=
    ⟨data.moments e l r (A.unit.trans B.unit.symm),pairs⟩
  exact three_tomography visible active connected (d.data R l r)
end ModularTime.Three
