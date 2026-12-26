import Formal.ClockOverlapPad

/-! Recheck the meaning of knowledge when the pads cease to be free.
Every alternative lamp assignment consistent with a visible report is
realized in the new physical support, even with both flag strings fixed. -/
noncomputable section
namespace ClockNetwork.Overlap.Pad
open Resident Wire
open Pair (Row)
open RingPair (Admitted)
open Resident.Ring (Mask turn)
variable {n : ℕ} [NeZero n] {r : Row n}

theorem realize (h : 2 ≤ n) (t : Local r) (v : World (Fin n)) (l : v.left = r.1.left) :
    ∃ s, Local s ∧ s.1.flags = r.1.flags ∧ s.2.flags = r.2.flags ∧
      s.1.data = v ∧ s.2.data = v := by
  obtain ⟨z,u,k,e,_⟩ := completion r.1.flags v 0 false
  obtain ⟨x,a,_,g⟩ := onto _ k
  have q : x.data = v := (congrArg Resident.Ring.world g).trans e
  have d : x.left = r.1.left := (congrArg World.left q).trans l
  obtain ⟨m,b,p,f,j⟩ := checked.mp t
  let y : Word n := {x with flags := r.2.flags}
  refine ⟨(x,y),checked.mpr ⟨?_,b,d.trans p,a.symm ▸ f,j⟩,a,rfl,q,q⟩
  rw [RingPair.possibilities h]
  refine ⟨a.symm ▸ m.1,?_⟩
  have alt : r.2.flags = turn r.1.flags ∨ r.2.flags = turn.symm r.1.flags := by
    obtain ⟨i,w⟩ := r
    exact ((RingPair.possibilities h i w).mp m).2.imp
      (congrArg Word.flags) (congrArg Word.flags)
  rcases alt with s|s
  · exact Or.inl (by simp [y,lift,a,s])
  · exact Or.inr (by simp [y,lift,a,s])

/-- The observable mask can be either bank or their union. Keeping
both flag patterns fixed gives the same test as all abstract worlds. -/
theorem unknown (h : 2 ≤ n) (t : Local r) (a : Mask n) (i : Fin n) :
    ¬Knows a r.1.data i ↔ ∃ s, Local s ∧ s.1.flags = r.1.flags ∧ s.2.flags = r.2.flags ∧
      view a s.1.data = view a r.1.data ∧ s.1.source i ≠ r.1.source i := by
  constructor
  · intro u
    unfold Knows at u
    push_neg at u
    obtain ⟨v,e,k⟩ := u
    obtain ⟨s,w,l,m,g,_⟩ := realize h t v (Pair.equal.mp e).1
    exact ⟨s,w,l,m,g.symm ▸ e,(congrArg (fun z => z.source i) g).trans_ne k⟩
  · rintro ⟨s,_,_,_,e,k⟩ u
    exact k (u s.1.data e)

theorem interior (h : 2 ≤ n) (t : Local r) {i : Fin n} (l : 0 < i.val) (u : i.val+1 < n) :
    Gain r.2.flags r.1.flags r.1.data i ↔ r.1.flags i = true ∧ r.2.flags i = false :=
  Network.inside h (valid t) r.1.data l u

end ClockNetwork.Overlap.Pad
