import Formal.ClockOverlapWindow

/-! The failed bonds require different mismatches. Their odd parity
forces at least three on every invalid pair passing the rung checks. -/
noncomputable section
namespace ClockNetwork.Overlap.Window
open Finset Resident
open Pair (Row)
open RingPair (Admitted atCell)
open Resident.Ring (Mask Good back ahead bad faults)
variable {n w : ℕ} {r : Row n}

def mismatch (r : Row n) (i : Fin n) := r.1.flags i ≠ r.2.flags i

theorem assigns (t : ∀ i, atCell r i) {i : Fin n} (f : bad r.1.flags i = true) :
    ∃ j, mismatch r j ∧ (i = j ∨ i = ahead j) := by
  by_cases k : r.1.flags i ≠ r.2.flags i
  · exact ⟨i,k,Or.inl rfl⟩
  have p := (t i).2 f
  refine ⟨back i,?_,Or.inr (Ring.ahead_back _).symm⟩
  intro eq
  exact p (by simp [not_not.mp k,eq])

theorem injective (t : ∀ i, atCell r i) {i j k : Fin n} (a : mismatch r k)
    (u : bad r.1.flags i = true) (v : bad r.1.flags j = true)
    (p : i = k ∨ i = ahead k) (q : j = k ∨ j = ahead k) : i = j := by
  have e := (t k).1
  rw [if_neg a] at e
  have g := e.1
  rcases p with rfl|rfl <;> rcases q with rfl|rfl <;> first | rfl | simp [Ring.gate,u,v] at g

theorem three [NeZero n] (a : Mask n) (e : ¬Good a) : 2 < (faults a).card := by
  have h := Ring.unavoidable a
  by_contra! k
  unfold Good at e
  have two : (faults a).card = 2 := by omega
  have p := Wire.odd a
  rw [loop] at p
  have f : (∏ i, sign (bad a i)) = ∏ _i ∈ faults a, (-1 : ℂ) := by
    rw [faults,prod_filter]
    rfl
  rw [f,prod_const,two] at p
  norm_num at p

theorem avoid (t : ∀ i, atCell r i) [NeZero n] (k : ¬Good r.1.flags) :
    ∃ i j l, mismatch r i ∧ mismatch r j ∧ mismatch r l ∧ i ≠ j ∧ i ≠ l ∧ j ≠ l := by
  obtain ⟨a,b,c,p,q,z,d,e,f⟩ := two_lt_card_iff.mp (three _ k)
  rw [Ring.fault] at p q z
  obtain ⟨i,u,r₁⟩ := assigns t p
  obtain ⟨j,v,r₂⟩ := assigns t q
  obtain ⟨l,g,r₃⟩ := assigns t z
  exact ⟨i,j,l,u,v,g,fun w => d (injective t u p q r₁ (w.symm ▸ r₂)),
    fun w => e (injective t u p z r₁ (w.symm ▸ r₃)),
    fun w => f (injective t v q z r₂ (w.symm ▸ r₃))⟩

def spaced (r : Row n) (w : ℕ) := ∀ i j, covers w i j → mismatch r i → mismatch r j → i = j

theorem far (u : spaced r w) {i j : Fin n} (a : mismatch r i) (b : mismatch r j)
    (d : i ≠ j) :
    (i.val+w ≤ j.val ∧ j.val+w ≤ i.val+n) ∨
    (j.val+w ≤ i.val ∧ i.val+w ≤ j.val+n) := by
  have p : ¬covers w i j := fun t => d (u i j t a b)
  have q : ¬covers w j i := fun t => d (u j i t b a).symm
  unfold covers at p q
  omega

theorem exact_check [NeZero n] (h : 2 ≤ n) (k : n < 3*w) :
    Admitted r ↔ (∀ i, atCell r i) ∧ spaced r w := by
  constructor
  · refine fun t => ⟨t.2,fun _ _ _ u v => ?_⟩
    by_contra d
    exact v (RingPair.unique h d t u)
  rintro ⟨t,s⟩
  refine ⟨?_,t⟩
  by_contra e
  obtain ⟨i,j,l,a,b,c,d,f,g⟩ := avoid t e
  have p := far s a b d
  have q := far s a c f
  have z := far s b c g
  omega

end ClockNetwork.Overlap.Window
