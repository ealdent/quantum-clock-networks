import Formal.ClockOverlapLine

/-! An internal pair suffices. Any legal bank and either orientation
can be placed at ANY position. The line has no privileged input bank. -/
noncomputable section
namespace ClockNetwork.Overlap.Stack
open Wire Resident RingPair
open Resident.Ring (Mask turn Good bad ahead back)
variable {n m : ℕ}

variable [NeZero m] {s t : Line n m} {k : ℕ}

theorem rigid (h : 2 ≤ n) (a : Valid s) (b : Valid t)
    (same : label s = label t) (i : Fin m) (agreeAt : s i = t i) : s = t := by
  have v := represents h a
  have w := represents h b
  rw [same] at v
  have p := congrFun v i
  rw [agreeAt,congrFun w i] at p
  have d := ((face (label t)).injective.iterate i.val) p
  exact v.trans ((congrArg (layout (m := m) (label t)) d.symm).trans w.symm)

theorem two_banks (h : 2 ≤ n) (a : Valid s) (b : Valid t)
    (u : k+1 < m) (e : window s k = window t k) : s = t := by
  have d : label s = label t := by rw [← shared h a u,← shared h b u,e]
  apply rigid h a b d ⟨k,by omega⟩
  have f : bank s k = bank t k := congrArg Prod.fst e
  simpa [bank,show k < m by omega] using f

theorem either_side (h : 2 ≤ n) (l : 2 ≤ m) (i : Fin m)
    (x : Word n) (a : Good x.flags) (b : Bool) :
    ∃! s : Line n m, Valid s ∧ label s = b ∧ s i = x := by
  let y := (face (!b))^[i.val] x
  have p := turns h a (!b) i.val
  have f : face (!b) = (face (n := n) b).symm := by cases b <;> rfl
  have v := works (m := m) h p b
  have d : label (layout (m := m) b y) = b := (laid_out (k := 0) h p b l).2
  have u : layout (m := m) b y i = x := by
    unfold layout y
    rw [f]
    exact Function.LeftInverse.iterate (Equiv.apply_symm_apply (face b)) i.val x
  exact ⟨_,⟨v,d,u⟩,fun t w => rigid h w.1 v (w.2.1.trans d.symm) i (w.2.2.trans u.symm)⟩

theorem every_pair (h : 2 ≤ n) (u : k+1 < m) {x y : Word n} (a : Admitted (x,y)) :
    ∃! s : Line n m, Valid s ∧ window s k = (x,y) := by
  obtain ⟨s,⟨v,d,p⟩,_⟩ := either_side h (by omega : 2 ≤ m) ⟨k,by omega⟩ x a.1 (side (x,y))
  have f : bank s k = x := by simpa [bank,show k < m by omega]
  have e : window s k = (x,y) := by
    rw [window,adjacent h v u,d,f,← follow h a]
  exact ⟨s,⟨v,e⟩,fun _ w => two_banks h w.1 v u (w.2.trans e.symm)⟩

end ClockNetwork.Overlap.Stack
