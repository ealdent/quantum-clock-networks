import Formal.ClockResidentView

/-! What the memory has to supply. Perfect retention of an old report
together with one new binary answer needs two distinct refinements for
each old report, regardless of how the answers are stored. -/
noncomputable section
namespace ClockNetwork.Resident
open StillGround

section Counting
variable {A B : Type} [Fintype A] [Fintype B]

theorem capacity (old : B → A) (extra : B → Bool)
    (branches : ∀ a b, ∃ v, old v = a ∧ extra v = b) :
    Fintype.card A * 2 ≤ Fintype.card B := by
  have onto : Function.Surjective (fun v => (old v, extra v)) := by
    rintro ⟨a,b⟩
    obtain ⟨v,h,g⟩ := branches a b
    exact ⟨v,Prod.ext h g⟩
  simpa using Fintype.card_le_of_surjective _ onto

/-- With a fixed finite alphabet, full support in both contexts
precludes learning even one fresh binary answer with exact recall. -/
theorem no_room [Nonempty A] (old : A → A) (extra : A → Bool) :
    ¬ ∀ a b, ∃ v, old v = a ∧ extra v = b := by
  intro h
  have := capacity old extra h
  have hp := Fintype.card_pos (α := A)
  omega

end Counting

variable {I : Type} {a : Cube I} {i : I}

/-- The report words that actually occur at a fixed mask. -/
abbrev Words (a : Cube I) := ↥(Set.range (see a))

def word (a : Cube I) (w : World I) : Words a := ⟨see a w,w,rfl⟩

theorem word_onto (a : Cube I) : Function.Surjective (word a) := by
  rintro ⟨_,w,rfl⟩
  exact ⟨w,rfl⟩

variable [DecidableEq I]

instance wordsFinite [Fintype I] (a : Cube I) : Fintype (Words a) := by
  classical
  exact Fintype.ofSurjective _ (word_onto a)

theorem first_half (h : a i = false) (w : World I) :
    restrictTo a (see (StillGround.flip i a) w) = see a w := by
  apply restore
  intro j hj
  have n : j ≠ i := by intro e; subst j; simp [h] at hj
  simp [StillGround.flip, n, hj]

def forget (h : a i = false) (v : Words (StillGround.flip i a)) : Words a :=
  ⟨restrictTo a v.val, by
    obtain ⟨w,e⟩ := v.property
    exact ⟨w, by rw [← e, first_half h]⟩⟩

/-- Both outcomes occur above the very same smaller record, without
altering any of its visible bits. -/
theorem both (h : a i = false) (r : Words a) (b : Bool) :
    ∃ v : Words (StillGround.flip i a), forget h v = r ∧ read v.val i = b := by
  obtain ⟨w,rfl⟩ := word_onto a r
  let t := if w.source i = b then w else twin i w
  have ht : t.source i = b ∧ see a t = see a w := by
    unfold t
    split
    · exact ⟨by assumption,rfl⟩
    · refine ⟨?_,unseen h w⟩
      simp only [twin, StillGround.flip, if_true]
      cases hw : w.source i <;> cases b <;> simp_all
  exact ⟨word _ t, Subtype.ext ((first_half h t).trans ht.2),
    ((one_more h).2.2 t).trans ht.1⟩

/-- One ordinary reversible contact also suffices to synthesize the
larger report from the two pieces of information. -/
theorem reassemble (h : a i = false) (v : Words (StillGround.flip i a)) :
    toggle i (read v.val i) (forget h v).val = v.val := by
  obtain ⟨w,rfl⟩ := word_onto _ v
  change toggle i (read (see _ w) i) (restrictTo a (see _ w)) = see _ w
  rw [first_half h, (one_more h).2.2, contact]

def branch (h : a i = false) : Words (StillGround.flip i a) ≃ Words a × Bool :=
  Equiv.ofBijective (fun v => (forget h v, read v.val i)) (by
    constructor
    · intro v w e
      obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
      apply Subtype.ext
      exact (reassemble h v).symm.trans (by rw [e₁, e₂, reassemble])
    · rintro ⟨r,b⟩
      obtain ⟨v,h₁,h₂⟩ := both h r b
      exact ⟨v,Prod.ext h₁ h₂⟩)

theorem doubles [Fintype I] (h : a i = false) :
    Fintype.card (Words (StillGround.flip i a)) = Fintype.card (Words a) * 2 := by
  simpa using Fintype.card_congr (branch h)

end ClockNetwork.Resident
