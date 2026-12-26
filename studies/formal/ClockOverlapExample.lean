import Formal.ClockOverlapRestricted

/-! A family of fully legal examples, including the original
111000 resident. Read both banks and the additional parity bit.
The earlier candidate may lack a specific answer or already have it. -/
noncomputable section
namespace ClockNetwork.Overlap.RingPair
open Wire Resident
open Pair (Row combined LearnedBoth)
open Resident.Ring (Mask stripe turn Good)
variable {n : ℕ}

def page (x : Word n) (m : ℕ) : Word n := {x with flags := stripe true m}
def spread (x : Word n) (m : ℕ) := (page x (m+1),page x m)

theorem page_turn (h : 2 ≤ n) (x : Word n) (m : ℕ) (u : m < n) :
    lift turn (page x m) = page x (m+1) := by
  let i : Fin n := ⟨m,u⟩
  have t : turn (stripe true m) = (stripe true (m+1) : Mask n) :=
    (Ring.on_fault h _ i (Ring.sole true i)).1.trans (Ring.stride h true i)
  simp [page,lift,t]

theorem page_back (h : 2 ≤ n) (x : Word n) (m : ℕ) (u : m < n) :
    lift turn.symm (page x (m+1)) = page x m :=
  (lift turn).symm_apply_eq.mpr (page_turn h x m u).symm

theorem spread_ok (h : 2 ≤ n) (x : Word n) (m : ℕ) (u : m + 1 < n) :
    Admitted (spread x m) := by
  rw [spread,possibilities h]
  refine ⟨?_,Or.inr (page_back h x m (by omega)).symm⟩
  change (Ring.faults (stripe true (m+1) : Mask n)).card = 1
  rw [Ring.sole true (⟨m+1,u⟩ : Fin n),Finset.card_singleton]

theorem both_masks (x : Word n) (m : ℕ) :
    combined (spread x m) = (stripe true (m+1) : Mask n) := by
  funext i
  simp only [combined,spread,page,stripe]
  split_ifs <;> first | rfl | omega

theorem tables (x : Word n) (m : ℕ) (u : m+2 < n) :
    Admitted (spread x (m+1)) ∧
    both turn.symm (spread x (m+1)) = spread x m ∧
    both turn (spread x (m+1)) = spread x (m+2) := by
  have h : 2 ≤ n := by omega
  exact ⟨spread_ok h x _ u,Prod.ext (page_back h x (m+1) (by omega)) (page_back h x m (by omega)),
    Prod.ext (page_turn h x _ u) (page_turn h x (m+1) (by omega))⟩

theorem novel (x : Word n) (m : ℕ) (u : m+2 < n) :
    let r := spread x (m+1)
    let i : Fin n := ⟨m+1,by omega⟩
    LearnedBoth (both turn.symm r) r r.1.data i ∧
    ¬ LearnedBoth (both turn r) r r.1.data i ∧ ¬ LearnedBoth r r r.1.data i := by
  obtain ⟨_,p,q⟩ := tables x m u
  dsimp only
  refine ⟨?_,?_,Pair.still _ _ _⟩
  · rw [p,Pair.joint_iff,both_masks,both_masks]
    let i : Fin n := ⟨m+1,by omega⟩
    rw [← show StillGround.flip i (stripe true (m+1)) = stripe true (m+2) from
      Ring.flip_stripe true i]
    exact (information _ i (by simp [i,stripe]) _).mpr
      ⟨⟨m+2,u⟩,by simp [i],by simp [stripe]⟩
  · rw [q,Pair.joint_iff,both_masks,both_masks]
    exact fun t => t.2.1 ((knows_iff _ _ _).mpr (Or.inl (by simp [stripe])))

/-- In six cells the three pairs are (110000,100000),
(111000,110000), (111100,111000). Lamp 3 has zero-based index 2. -/
theorem six (x : Word 6) :
    let r := spread x 2
    Admitted r ∧ Admitted (spread x 1) ∧ Admitted (spread x 3) ∧
    LearnedBoth (spread x 1) r x.data 2 ∧ ¬ LearnedBoth (spread x 3) r x.data 2 ∧
    ∀ {X : Type} (f : Row 6 → X), Matches f → f r = f (spread x 1) ∧ f r = f (spread x 3) := by
  have h : 2 ≤ 6 := by decide
  obtain ⟨t,a,b⟩ := tables x 1 (by decide)
  obtain ⟨l,p,_⟩ := novel x 1 (by decide)
  rw [a] at l
  rw [b] at p
  refine ⟨t,spread_ok h _ _ (by decide),spread_ok h _ _ (by decide),l,p,?_⟩
  intro X f k
  rw [← a,← b]
  exact ⟨k _ _ t (behind h t).1 (Or.inr (behind h t).2),(either h f).mp k _ t⟩

end ClockNetwork.Overlap.RingPair
