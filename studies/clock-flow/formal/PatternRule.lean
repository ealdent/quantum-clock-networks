import ClockFlow.ScheduleAccess
import ClockFlow.PhaseCube

/-! Each excluded group needs at least one additional setting.
The requirements are all implications true on the prescribed family. -/
noncomputable section
namespace ClockFlow.Schedule
open Matrix Finset Conserving Tag Order Cube
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I J D : Type*} [Fintype J] [DecidableEq J]
  {A B U : Finset J} {i : J} {C : Finset J → Prop}
  {x y : Bits J} {a : ℝ}

abbrev Rule (J : Type*) := Finset J × J

def needsSlot (C : Finset J → Prop) (A : Finset J) (i : J) :=
  ∀ U, C U → A ⊆ U → i ∈ U

def rules (C : Finset J → Prop) : Finset (Rule J) := by
  classical
  exact univ.filter fun r => r.2 ∉ r.1 ∧ needsSlot C r.1 r.2

theorem mem_rules {r : Rule J} :
    r ∈ rules C ↔ r.2 ∉ r.1 ∧ needsSlot C r.1 r.2 := by
  classical
  simp [rules]

theorem forces (c : Family C) (n : ¬ C A) : ∃ i, (A,i) ∈ rules C := by
  classical
  let candidates := univ.filter (fun U => C U ∧ A ⊆ U)
  have e : candidates.Nonempty := ⟨univ,mem_filter.mpr ⟨mem_univ _,c.all,subset_univ A⟩⟩
  obtain ⟨B,b,v⟩ := exists_min_image candidates Finset.card e
  obtain ⟨_,f,h⟩ := mem_filter.mp b
  have z : ¬ B ⊆ A := fun r => n ((Finset.Subset.antisymm r h) ▸ f)
  obtain ⟨i,w,k⟩ := not_subset.mp z
  refine ⟨i,mem_rules.mpr ⟨k,?_⟩⟩
  intro U u a
  have m : B ∩ U ∈ candidates :=
    mem_filter.mpr ⟨mem_univ _,c.meet f u,subset_inter h a⟩
  have t : B ∩ U=B := eq_of_subset_of_card_le inter_subset_left (v _ m)
  exact inter_subset_right (show i ∈ B ∩ U by rw [t]; exact w)

theorem nonempty_rule (c : Family C) {r : Rule J} (m : r ∈ rules C) :
    r.1.Nonempty := by
  by_contra n
  have e := not_nonempty_iff_eq_empty.mp n
  exact notMem_empty _ ((mem_rules.mp m).2 ∅ c.empty (by rw [e]))


def proper (R : Finset (Rule J)) := ∀ r ∈ R, r.1.Nonempty

def satisfies (R : Finset (Rule J)) (A : Finset J) :=
  ∀ r ∈ R, r.1 ⊆ A → r.2 ∈ A

theorem rule_test (c : Family C) (A : Finset J) : satisfies (rules C) A ↔ C A := by
  constructor
  · intro s
    by_contra n
    obtain ⟨i,r⟩ := forces c n
    exact (mem_rules.mp r).1 (s _ r (Finset.Subset.refl _))
  exact fun m _ h b => (mem_rules.mp h).2 _ m b

theorem proper_rules (c : Family C) : proper (rules C) :=
  fun _ m => nonempty_rule c m

end ClockFlow.Schedule
