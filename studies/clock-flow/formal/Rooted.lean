import ClockFlow.Compatibility

/-! Choose a reference after the tests. Turn each recovered partition
toward the side away from that reference. Compatibility survives reversal. -/
noncomputable section
namespace ClockFlow.Bonds
open Finset Complex
open scoped ComplexConjugate
variable {P V : Type*} {e f : Bond V} {d k : V → ℂ}

def reverse (e : Bond V) : Bond V := ⟨e.b,e.a,conj e.g,e.ne.symm,
  fun h => e.live (by simpa using congrArg (starRingEnd ℂ) h)⟩

def orient (e : Bond V) (d : V → ℂ) (o : V) := if d o = 0 then e else reverse e

theorem orient_spec (e : Bond V) (d : V → ℂ) (o : V) :
    orient e d o = e ∨ orient e d o = reverse e := by unfold orient; split <;> simp

theorem Compatible.symm (c : Compatible e f d k) : Compatible f e k d :=
  ⟨c.2.1,c.1,fun j => (c.2.2 j).symm⟩

theorem Compatible.rev (c : Compatible e f d k) :
    Compatible (reverse e) f (1-d) k := by
  obtain ⟨a,b,w⟩ := c
  exact ⟨by simp [a],b.symm,fun j => by simpa [reverse,← b] using w j⟩

variable [Fintype V]

def shore (d : V → ℂ) (o : V) := univ.filter fun j => d j ≠ d o

def lamp (A : Finset V) (j : V) : ℂ := by classical exact if j ∈ A then 1 else 0

omit [Fintype V] in
theorem lamp_spec (A : Finset V) (j : V) : lamp A j = 0 ∨ lamp A j = 1 := by
  unfold lamp; split <;> simp

omit [Fintype V] in
theorem lamp_eq {A : Finset V} {i j : V} :
    lamp A i = lamp A j ↔ (i ∈ A ↔ j ∈ A) := by
  classical
  by_cases a : i ∈ A <;> by_cases b : j ∈ A <;> simp [lamp,a,b]

variable [DecidableEq V] {L : Law V}

theorem Cut.reverse (c : Cut L e d) (h : Simple L) :
    Cut L (Bonds.reverse e) (1-d) := by
  refine ⟨⟨by simp [Bonds.reverse,c.real],by simp [Bonds.reverse,c.finish],
    by simp [Bonds.reverse,c.start],?_⟩,fun i => ?_⟩
  · rw [map_sub,h.zero,c.eqn]
    simp only [Bonds.reverse,dip,c.real,smul_sub]
    abel
  rcases c.binary i with u|u <;> simp [u]

theorem Cut.oriented (c : Cut L e d) (o : V) :
    (orient e d o = e ∧ lamp (shore d o) = d) ∨
    (orient e d o = Bonds.reverse e ∧ lamp (shore d o) = 1-d) := by
  rcases c.binary o with a|a
  · left
    refine ⟨by simp [orient,a],?_⟩
    funext j
    rcases c.binary j with w|w <;> simp [lamp,shore,a,w]
  right
  refine ⟨by simp [orient,a],?_⟩
  funext j
  rcases c.binary j with w|w <;> simp [lamp,shore,a,w]

theorem Cut.rooted (c : Cut L e d) (h : Simple L) (o : V) :
    Cut L (orient e d o) (lamp (shore d o)) := by
  rcases c.oriented o with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b]
  · exact c
  exact c.reverse h

theorem Compatible.rooted (w : Compatible e f d k) (c : Cut L e d) (q : Cut L f k)
    (o : V) :
    Compatible (orient e d o) (orient f k o) (lamp (shore d o)) (lamp (shore k o)) := by
  rcases c.oriented o with ⟨a,b⟩|⟨a,b⟩ <;> rcases q.oriented o with ⟨u,v⟩|⟨u,v⟩ <;> rw [a,b,u,v]
  · exact w
  · exact w.symm.rev.symm
  · exact w.rev
  · exact w.rev.symm.rev.symm

/-- For each unordered pair, choose either contact as the first twist.
This is a convention for setting a static matrix. -/
structure Challenges (L : Law V) (E : P → Bond V) : Prop where
  single : ∀ i, Tests L (E i)
  pair : ∀ i j, i ≠ j → Tests (twist L (E i) I) (E j) ∨ Tests (twist L (E j) I) (E i)

structure Family (L : Law V) (E : P → Bond V) (o : V) (D : P → Finset V) : Prop where
  off : ∀ i, o ∉ D i
  cut : ∀ i, Cut L (E i) (lamp (D i))
  joint : ∀ i j, i ≠ j → Compatible (E i) (E j) (lamp (D i)) (lamp (D j))

theorem family_of_cuts (h : Simple L) {E : P → Bond V} (o : V) (d : P → V → ℂ)
    (c : ∀ i, Cut L (E i) (d i)) (w : ∀ i j, i ≠ j → Compatible (E i) (E j) (d i) (d j)) :
    ∃ (F : P → Bond V) (D : P → Finset V), (∀ i, F i = E i ∨ F i = reverse (E i)) ∧ Family L F o D := by
  refine ⟨fun i => orient (E i) (d i) o,fun i => shore (d i) o,fun i => orient_spec _ _ _,
    fun i => by simp [shore],fun i => (c i).rooted h o,?_⟩
  exact fun i j ne => (w i j ne).rooted (c i) (c j) o

theorem from_challenges (h : Simple L) {E : P → Bond V} (p : Challenges L E) (o : V) :
    ∃ (F : P → Bond V) (D : P → Finset V), (∀ i, F i = E i ∨ F i = reverse (E i)) ∧ Family L F o D := by
  choose d c using fun i => cut_of_tests h (p.single i)
  apply family_of_cuts h o d c
  intro i j ne
  rcases p.pair i j ne with q|q
  · exact compatible h (c i) (c j) q
  exact (compatible h (c j) (c i) q).symm

end ClockFlow.Bonds
