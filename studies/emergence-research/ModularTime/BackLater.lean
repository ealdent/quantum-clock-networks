import ModularTime.BackStart

noncomputable section
namespace ModularTime.ReturnTest
open Set Filter Submodule
open scoped InnerProductSpace ComplexConjugate Topology

variable {f g : Table} {m n : ℕ}

def Crossed (f : Table) (n : ℕ) :=
  ∃ w : Word, w.length=n ∧ area (f w.tail) (f w.dropLast) ≠ 0

theorem Pivot.pad (u : Pivot f n) (dup : Copies f) (hn : 2 ≤ n) :
    Pivot f (n+1) ∧ Crossed f (n+1) := by
  obtain ⟨w,h,ne⟩ := u
  match w with
  | [] | [_] => simp at h; omega
  | r::s::v =>
    have hl : (r::r::s::v).length=n+1 := by rw [List.length_cons,h]
    have e : f (r::r::s::v).dropLast = f (r::s::v).dropLast := by
      rw [List.dropLast_cons₂,List.dropLast_cons₂,dup]
    constructor
    · refine ⟨_,hl,?_⟩
      rwa [dup,e]
    · refine ⟨_,hl,?_⟩
      rwa [List.tail_cons,e]

theorem later (a : Regular f m) (b : Varies g m) (af : Flip f) (ag : Flip g)
    (e : Readings f g m) (prev : Agree f g n) (u : Crossed f (n+1)) (le : n+1 ≤ m) :
    Agree f g (n+1) := by
  intro w hw
  rcases lt_or_eq_of_le hw with lt|len
  · exact prev w (by omega)
  obtain ⟨v,hv,ne⟩ := u
  obtain ⟨r,hr,h0,h1⟩ := segment v w (hv.trans len.symm)
  have lo := hr.le.trans (hv.le.trans le)
  have h := area_line (a r.tail (by simp only [List.length_tail]; omega))
    (a r.dropLast (by simp only [List.length_dropLast]; omega))
  simp only [at_tail,at_drop] at h
  rw [← h1]
  refine cancel_line h (by simpa only [h0] using ne) (a r lo).continuous (b r lo)
    (fun t ht => ?_) 1
  have l : (atTime r t).length=n+1 := by simp [hr,hv]
  exact cross_fix (e.forward prev l le) (e.backward af ag prev l le) ht

end ModularTime.ReturnTest

