import ClockFlow.PatternOnly

/-! A requirement using all but one output vanishes from every
test of fewer outputs, for every setting. The marginal is exactly uniform. -/
noncomputable section
namespace ClockFlow.Schedule
open Matrix Finset Conserving Tag Order Cube
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I J D : Type*} [Fintype J] [DecidableEq J]
  {A B U : Finset J} {i : J} {C : Finset J → Prop}
  {x y : Bits J} {a : ℝ}
variable [Fintype I] [DecidableEq I] {w : Bits J → Bits J → ℝ}
  {E : D → Operator I}
variable {n : ℕ} {π ρ : J ≃ Fin n}
variable {R : Finset (Rule J)}

def missing (i : J) := (univ : Finset J).erase i

def lastRules (i : J) : Finset (Rule J) := (missing i).image fun j => (missing j,j)

theorem last_rule {r : Rule J} :
    r ∈ lastRules i ↔ r.2≠i ∧ r.1=missing r.2 := by
  constructor
  · intro t
    obtain ⟨j,b,rfl⟩ := mem_image.mp t
    exact ⟨(mem_erase.mp b).1,rfl⟩
  rintro ⟨d,e⟩
  exact mem_image.mpr ⟨r.2,mem_erase.mpr ⟨d,mem_univ _⟩,by simp [← e]⟩

theorem proper_last (i : J) : proper (lastRules i) := by
  intro r t
  obtain ⟨d,e⟩ := last_rule.mp t
  rw [e]
  exact ⟨i,mem_erase.mpr ⟨Ne.symm d,mem_univ _⟩⟩

theorem ignore_large (h : ∀ r ∈ R, ¬r.1 ⊆ A) (a : ℝ) (x : Bits J) :
    group (hide false A) (law R a x) =
      group (hide false A) (fun _ => 1/size J) := by
  funext z
  rw [project_law,project_signal,sum_eq_zero (fun r t => by
    rw [contrast,char_hidden (h r t),mul_zero]),mul_zero,add_zero]
  unfold group
  rw [sum_div]
  exact sum_congr rfl fun y _ => by split <;> simp

theorem hidden (i : J) (h : A.card+1<Fintype.card J) (a : ℝ) (x : Bits J) :
    group (hide false A) (law (lastRules i) a x)=
      group (hide false A) (fun _ => 1/size J) := by
  apply ignore_large
  intro r t b
  have m := card_le_card b
  rw [(last_rule.mp t).2,missing,card_erase_of_mem (mem_univ _),card_univ] at m
  omega

theorem last_requirement (i : J) (A : Finset J) :
    satisfies (lastRules i) A ↔ ∀ j, j≠i → missing j ⊆ A → j ∈ A := by
  constructor
  · intro h j d s
    exact h (missing j,j) (last_rule.mpr ⟨d,rfl⟩) s
  intro h r t u
  rw [(last_rule.mp t).2] at u
  exact h r.2 (last_rule.mp t).1 u

end ClockFlow.Schedule
