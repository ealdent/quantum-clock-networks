import Formal.ClockOverlapCarrier

/-! From the physical couplings to the two compatible overlaps.
The operator includes both contacts with equal coefficients. -/
noncomputable section
namespace ClockNetwork.Overlap.Book
open Finset Resident Resident.Ring Resident.Ring.Panel
variable {n : ℕ} [NeZero n] (h : 2 ≤ n) (q : Mask n)

abbrev Position (n : ℕ) := Legal n × Bool

theorem spin (x : Position n) :
    invert (site x.1) (embed x) = embed (exchange x) := by
  refine Prod.ext rfl ?_
  funext i
  by_cases k : i = site x.1 <;> simp [invert,exchange,embed,StillGround.flip,k]

theorem previous (a : Legal n) : site (shift.symm a) = back (site a) := by
  rw [← back_ahead (site (shift.symm a)),← location,Equiv.apply_symm_apply]

include h

theorem forward (x : Position n) :
    bond q (site x.1) (embed x) = embed (join shift (test q) x) := by
  obtain ⟨a,b⟩ := x
  rw [join_at,bond,if_pos (show gate (embed (a,b)).1 (site (a,b).1) = true from
    (gate_iff h (one a) _).mpr (Or.inl rfl))]
  refine Prod.ext (in_place h a).symm ?_
  funext j
  have k := (sep h (site a)).2
  have d := (localize a (site a)).mpr rfl
  by_cases z : j = site a
  · subst j
    simp [place,embed,d,location,k,Ne.symm k]
  by_cases r : j = ahead (site a)
  · subst j
    simp [place,embed,d,location,k,test]
  simp [place,embed,z,r,location]

theorem backward (x : Position n) :
    bond q (back (site x.1)) (embed x) = embed ((join shift (test q)).symm x) := by
  have t := forward h q ((join shift (test q)).symm x)
  rw [Equiv.apply_symm_apply] at t
  have w : site ((join shift (test q)).symm x).1 = back (site x.1) := previous x.1
  rw [w] at t
  rw [← t,back_bond h q _ _]

theorem inactive (x : Position n) (i : Fin n) (a : i ≠ site x.1) (b : i ≠ back (site x.1)) :
    bond q i (embed x) = embed x := by
  rw [bond,if_neg]
  exact fun t => ((gate_iff h (one x.1) i).mp t).elim a b

/-- Derive the connecting matrix, without assuming a name for either
endpoint. It is nonzero between just the two readings that agree. -/
theorem matching (a : Legal n) (b c : Bool) :
    bond q (site a) (embed (a,b)) = embed (shift a,c) ↔
      shares (port (test q a) b) (port (test q (shift a)) c) := by
  rw [forward h q (a,b),distinct.eq_iff,edge]
  rfl

theorem valid_bond (x : Raw n) (i : Fin n) (t : penalty x = 0) :
    penalty (bond q i x) = 0 := by
  obtain ⟨z,rfl⟩ := (clean x).mp t
  apply (clean _).mpr
  by_cases a : i = site z.1
  · exact ⟨_,a.symm ▸ forward h q z⟩
  by_cases b : i = back (site z.1)
  · exact ⟨_,b.symm ▸ backward h q z⟩
  exact ⟨z,inactive h q z i a b⟩

omit h in
theorem valid_spin (x : Raw n) (i : Fin n) (a : bad x.1 i = true) (t : penalty x = 0) :
    penalty (invert i x) = 0 := by
  obtain ⟨z,rfl⟩ := (clean x).mp t
  rw [(localize z.1 i).mp a,spin]
  exact (clean _).mpr ⟨_,rfl⟩

end ClockNetwork.Overlap.Book
