import Formal.ClockResidentExtract
import Formal.ClockResidentAdjacent

/-! The domain of the local test is the entire matching. It contains
both extremes. Nobody need see the selected flag or discard one of its
values to identify a pair. The independent claim may use all remaining
quantum registers, including any extra, jointly measurable copy. -/
noncomputable section
namespace ClockNetwork.Resident.Ring.Cell
open Finset StillGround
variable {m : ℕ} [NeZero m]

def base (e : Edge m) := (endAt e (!e.1)).val

omit [NeZero m] in
theorem dark_base (e : Edge m) : base e (site e.2) = false := by
  change stripe e.1 (place e.2 (!e.1)).val (site e.2) = false
  obtain ⟨b,k⟩ := e
  cases b <;> simp [site,stripe,place]

omit [NeZero m] in
theorem opposite_base (e : Edge m) : StillGround.flip (site e.2) (base e) = (endAt e e.1).val := by
  simp only [base,opposite_end,Bool.not_not]

theorem all_cases (v : Legal (2*m)) :
    ∃ e : Edge m, ports.index v.val = site e.2 ∧
      (v.val = base e ∨ v.val = StillGround.flip (site e.2) (base e)) := by
  obtain ⟨⟨e,t⟩,rfl⟩ := matchAll.surjective v
  refine ⟨e,on_pair e t,?_⟩
  change (endAt e t).val = _ ∨ (endAt e t).val = _
  rw [opposite_base,base]
  cases v : e.1 <;> cases t <;> simp

omit [NeZero m] in
theorem slice (e : Edge m) (a : Mask (2*m)) :
    (∀ j, j ≠ site e.2 → a j = base e j) ↔
      a = base e ∨ a = StillGround.flip (site e.2) (base e) := by
  constructor
  · intro h
    by_cases p : a (site e.2) = base e (site e.2)
    · exact .inl (funext fun j => by by_cases hj : j = site e.2; exact hj.symm ▸ p; exact h _ hj)
    · exact .inr (mark_flip _ _ _ (fun j hj => (h j hj).symm) (Ne.symm p)).symm
  · rintro (rfl|rfl) j h <;> simp [StillGround.flip,h]

def localState (e : Edge m) (c : ℂ) :=
  extract (base e) (site e.2) (ray plain c)

theorem from_ring (e : Edge m) {c : ℂ}
    (hc : (Fintype.card (Data (2*m)) : ℝ) * Complex.normSq c = 2) :
    Ideal (localState e c) := by
  apply cell (base e) (site e.2) (endAt e (!e.1)).property _ (dark_base e) c hc
  rw [opposite_base]
  exact (endAt e e.1).property

theorem independent {R : Type} [Fintype R] (e : Edge m) {c : ℂ}
    (hc : (Fintype.card (Data (2*m)) : ℝ) * Complex.normSq c = 2)
    (L : (Data (2*m) → ℂ) →ₗ[ℂ] (R → ℂ)) (hL : ∀ v, Law.mass (L v) = Law.mass v)
    (B : R → Mask (2*m)) :
    let P := applyOutside (localState e c) L
    let j := adjacentWeight P (base e) (site e.2) B
    reject P = 0 ∧ j ≤ 3/4 ∧ ∀ p, accuracy P p = 1 → j ≤ 1/2 := by
  obtain ⟨h,_,_,z⟩ := tests _ (outside _ L hL (from_ring e hc))
  exact ⟨z,no_duplicate _ _ _ B h z,confirmed _ _ _ B h z⟩

end ClockNetwork.Resident.Ring.Cell
