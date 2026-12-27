import Formal.ClockOverlapNames
import Formal.ClockResidentArc
import Formal.ClockResidentCovers

/-! Realise the loop on the undated notebook. The only extra local
setting chooses whether a pair of adjacent readings must have parity
zero or the local flag. No list of flag patterns is used by a cell. -/
noncomputable section
namespace ClockNetwork.Overlap.Book
open Finset Resident Resident.Ring Resident.Ring.Panel
variable {n : ℕ} [NeZero n]

theorem single (h : 2 ≤ n) : Single (shift (n := n)) :=
  fun _ k => constant h _ k

def site (a : Legal n) : Fin n := (coords.symm a).2

theorem one (a : Legal n) : faults a.val = {site a} := by
  obtain ⟨⟨b,i⟩,rfl⟩ := coords.surjective a
  rw [site,Equiv.symm_apply_apply]
  exact sole b i

theorem localize (a : Legal n) (i : Fin n) : bad a.val i = true ↔ i = site a := by
  rw [← fault,one,mem_singleton]

theorem location (a : Legal n) : site (shift a) = ahead (site a) := by
  symm
  rw [← localize]
  change bad (turn a.val) _ = true
  rw [turn_bad,back_ahead,localize]

theorem in_place (h : 2 ≤ n) (a : Legal n) :
    (shift a).val = StillGround.flip (site a) a.val := by
  have k := (on_fault h a.val _ (one a)).1
  rw [link,if_pos ((gate_iff h (one a) _).mpr (Or.inl rfl))] at k
  exact k

/-- The neighbours are recovered as unordered covers of distinguishability. -/
theorem contacts (h : 2 ≤ n) (a b : Legal n) :
    Cover a.val b.val ∨ Cover b.val a.val ↔ b = shift a ∨ b = shift.symm a := by
  rw [covers h a.property b.property,lower h a.property b.property]
  have k := on_fault h a.val _ (one a)
  have e (i : Fin n) : More a.val i ∨ Less a.val i ↔ gate a.val i = true := by
    rw [(compare _ _).1,(compare _ _).2]
    cases a.val i <;> simp
  constructor
  · intro t
    obtain ⟨i,u,r⟩ : ∃ i, (More a.val i ∨ Less a.val i) ∧ b.val = link i a.val := by
      rcases t with ⟨i,g,v⟩|⟨i,g,v⟩
      · exact ⟨i,Or.inl g,v⟩
      · exact ⟨i,Or.inr g,v⟩
    rcases (gate_iff h (one a) _).mp ((e i).mp u) with rfl|rfl
    · exact Or.inl (Subtype.ext (r.trans k.1.symm))
    · exact Or.inr (Subtype.ext (r.trans k.2.symm))
  · intro t
    obtain ⟨i,g,d⟩ : ∃ i, gate a.val i = true ∧ b.val = link i a.val := by
      rcases t with rfl|rfl
      · exact ⟨_,(gate_iff h (one a) _).mpr (Or.inl rfl),k.1⟩
      · exact ⟨_,(gate_iff h (one a) _).mpr (Or.inr rfl),k.2⟩
    rcases (e i).mpr g with u|u
    · exact Or.inl ⟨i,u,d⟩
    · exact Or.inr ⟨i,u,d⟩

def test (q : Mask n) (a : Legal n) := q (site a) && a.val (site a)

theorem nearby (q : Mask n) (a : Legal n) (i : Fin n) (k : bad a.val i = true) :
    test q a = (q i && a.val i) := by rw [(localize a i).mp k,test]

theorem both (q : Mask n) (b : Bool) (i : Fin n) :
    test q (coords (b,i)) = (q i && !b) := by
  rw [test,site,Equiv.symm_apply_apply]
  change (q i && stripe b i.val i) = _
  simp [stripe]

theorem twice (q : Mask n) : loop (test q) = loop q := by
  rw [loop,← Equiv.prod_comp coords (fun v => sign (test q v)),Fintype.prod_prod_type,
    Fintype.prod_bool]
  simp [both,loop]

theorem classification (h : 2 ≤ n) (q : Mask n) :
    (∃ r, Section shift (test q) r) ↔ loop q = 1 := by
  letI : Nonempty (Legal n) := ⟨coords (true,0)⟩
  rw [global (single h),twice]

theorem uniform : loop (test (fun _ : Fin n => true)) = (-1:ℂ)^n := by
  rw [twice]
  simp [loop]

end ClockNetwork.Overlap.Book
