import Conjugate

/- Every word whose points lie at different heights is a combination of columns with letters of the first row in front. So it belongs to a pair made in the same way, and combinations of such words have no negative length. -/
namespace Reduced
open Swaps Mirror Weave Entries Relations Poles Column Pile Match Conjugate

variable [DecidableEq Right]

/-- States made from the points of a finite set: columns with letters of the first row in front, and combinations. -/
inductive Built : Finset Right → State → Prop
  | column (B : Finset Right) : Built B (column B)
  | raise (b : Bool) {z : Right} {H : Finset Right} {q : State} : z ∉ H → Built H q → Built (insert z H) (entry false b z q)
  | zero (H : Finset Right) : Built H 0
  | add {H : Finset Right} {q r : State} : Built H q → Built H r → Built H (q + r)
  | smul (k : ℂ) {H : Finset Right} {q : State} : Built H q → Built H (k • q)

theorem Built.sum {κ : Type*} {H : Finset Right} (s : Finset κ) (f : κ → State) (h : ∀ i ∈ s, Built H (f i)) : Built H (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Built.zero H
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- **Letters of the second row lead from such states to such states.** -/
theorem Built.lower {H : Finset Right} {q : State} (h : Built H q) : ∀ (b : Bool) {z : Right}, z ∉ H → Built (insert z H) (entry true b z q) := by
  induction h with
  | column B =>
    intro b z hz
    cases b
    · rw [off_column B hz]
      refine (((Built.column B).raise true hz).smul _).add (Built.sum _ _ fun u hu => Built.smul _ ?_)
      have e : insert z B = insert u (insert z (B.erase u)) := by rw [Finset.insert_comm, Finset.insert_erase hu]
      rw [e]
      exact (Built.column _).raise true fun m => (Finset.mem_insert.mp m).elim (fun e => hz (e ▸ hu)) (Finset.notMem_erase u B)
    · rw [← column_insert hz]
      exact Built.column _
  | @raise d x H q hx _ ih =>
    intro b z hz
    have zx : z ≠ x := fun e => hz (e ▸ Finset.mem_insert_self _ _)
    have zH : z ∉ H := fun m => hz (Finset.mem_insert_of_mem m)
    have ne := apart zx
    have xz : x ∉ insert z H := fun m => (Finset.mem_insert.mp m).elim (fun e => zx e.symm) hx
    have o := order z x true b false d q
    have e : entry true b z (entry false d x q) = (1 / (z.1 - x.1)) • ((z.1 - x.1) • entry false d x (entry true b z q) + entry false b x (entry true d z q) + (-1 : ℂ) • entry false b z (entry true d x q)) := by
      rw [← o]
      match_scalars <;> field_simp
      ring
    rw [e]
    refine Built.smul _ ((Built.add (Built.smul _ ?_) ?_).add (Built.smul _ ?_))
    · rw [Finset.insert_comm]
      exact (ih b zH).raise d xz
    · rw [Finset.insert_comm]
      exact (ih d zH).raise b xz
    · exact (ih d hx).raise b hz
  | zero H => intro b z _; rw [map_zero]; exact Built.zero _
  | add _ _ h h' => intro b z hz; rw [map_add]; exact (h b hz).add (h' b hz)
  | smul k _ h => intro b z hz; rw [map_smul]; exact (h b hz).smul k

/-- Such states belong to pairs made in the same way, if the points lie at different heights. -/
theorem Built.made {H : Finset Right} {q : State} (h : Built H q) (tidy : Tidy H) : ∃ x, Made (q, x) := by
  induction h with
  | column B => exact ⟨_, Made.pole tidy⟩
  | raise b _ _ ih =>
    obtain ⟨x, hx⟩ := ih tidy.of_insert
    exact ⟨_, hx.raise b _⟩
  | zero => exact ⟨0, Made.zero⟩
  | add _ _ h h' =>
    obtain ⟨x, hx⟩ := h tidy
    obtain ⟨y, hy⟩ := h' tidy
    exact ⟨_, hx.add hy⟩
  | smul k _ h =>
    obtain ⟨x, hx⟩ := h tidy
    exact ⟨_, hx.smul k⟩

omit [DecidableEq Right] in
/-- The heights of the points of a word. -/
def heights (w : Word Place) : List ℝ := w.map fun l => l.1.1.1.im

/-- The points of a word. -/
def points (w : Word Place) : Finset Right := (w.map fun l => l.1.1).toFinset

/-- A word whose points lie at different heights is made from its points. -/
theorem word_built (w : Word Place) (h : (heights w).Nodup) : Built (points w) (state (word w)) ∧ Tidy (points w) := by
  induction w with
  | nil =>
    refine ⟨?_, fun u hu => absurd hu (by simp [points])⟩
    have : state (word ([] : Word Place)) = column ∅ := column_empty.symm
    rw [this]
    exact Built.column ∅
  | cons l r ih =>
    obtain ⟨⟨z, a⟩, b⟩ := l
    obtain ⟨hz, hr⟩ := List.nodup_cons.mp h
    obtain ⟨br, tr⟩ := ih hr
    have far : ∀ k ∈ points r, z.1.im ≠ k.1.im := fun k hk e => hz (by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hk)
      exact List.mem_map.mpr ⟨l, hl, e.symm⟩)
    have e : points (((z, a), b) :: r) = insert z (points r) := by simp [points]
    have nz : z ∉ points r := fun m => far z m rfl
    rw [e, ← put_word, ← entry_state]
    refine ⟨?_, fun u hu k hk ne => ?_⟩
    · cases a
      · exact br.raise b nz
      · exact br.lower b nz
    · rcases Finset.mem_insert.mp hu with eu | mu <;> rcases Finset.mem_insert.mp hk with ek | mk
      · exact absurd (eu.trans ek.symm) ne
      · exact eu ▸ far k mk
      · exact ek ▸ (far u mu).symm
      · exact tr u mu k mk ne

/-- **A combination of words, each with points at different heights, has no negative length.** -/
theorem level_pos (x : Acts) (h : ∀ w ∈ x.support, (heights w).Nodup) : 0 ≤ (meet (bar facing x) x).re := by
  have m : ∀ s : Finset (Word Place), (∀ w ∈ s, (heights w).Nodup) → ∃ y, Made (state (∑ w ∈ s, x w • word w), y) := fun s hs => by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by rw [Finset.sum_empty, map_zero]; exact Made.zero⟩
    | insert w s hw ih =>
      obtain ⟨y, hy⟩ := ih fun w hw => hs w (Finset.mem_insert_of_mem hw)
      obtain ⟨b, t⟩ := word_built w (hs w (Finset.mem_insert_self _ _))
      obtain ⟨z, hz⟩ := b.made t
      rw [Finset.sum_insert hw, map_add, map_smul]
      exact ⟨_, (hz.smul _).add hy⟩
  obtain ⟨y, hy⟩ := m x.support h
  have e : ∑ w ∈ x.support, x w • word w = x := by simpa [word, Finsupp.sum] using Finsupp.sum_single x
  rw [e] at hy
  have := made_pos hy
  rwa [back_state, product_state] at this

#print axioms Built.sum
#print axioms Built.lower
#print axioms Built.made
#print axioms word_built
#print axioms level_pos
end Reduced
