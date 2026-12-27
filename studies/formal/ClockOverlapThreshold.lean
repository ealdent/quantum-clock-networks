import Formal.ClockOverlapCoverage

/-! Each compatible family of visible reports comes from actual
physical words. To witness sharpness let the spatial stack begin
with the all-dark pattern and take the increasing prefixes. -/
noncomputable section
namespace ClockNetwork.Overlap.Stack
open Wire Resident RingPair
open Resident.Ring (Mask turn Good bad ahead back)
variable {n m : ℕ}

variable [NeZero n] [NeZero m]

theorem realizes (w : World (Fin n)) : ∃ x : Word n, x.data = w := by
  obtain ⟨z,u,c,p,_⟩ := completion (Book.blank false) w 0 false
  obtain ⟨x,_,_,e⟩ := onto _ c
  exact ⟨x,by rw [Word.data,e,p]⟩

def stairs (x : Word n) : Line n m := layout true (page x 0)

theorem staircase (h : 2 ≤ n) (x : Word n) : Valid (stairs (m := m) x) := by
  have a : Good (page x 0).flags := by
    change (Ring.faults (Ring.stripe true (0 : Fin n).val : Mask n)).card = 1
    rw [Ring.sole,Finset.card_singleton]
  exact works h a true

omit [NeZero n] [NeZero m] in
theorem page_at (h : 2 ≤ n) (l : m ≤ n) (x : Word n) (i : Fin m) :
    stairs x i = page x i := by
  have aux (k : ℕ) (u : k ≤ n) : (face true)^[k] (page x 0) = page x k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply',ih (by omega)]
      exact page_turn h x k (by omega)
  exact aux i.val (by omega)

omit [NeZero n] [NeZero m] in
theorem no_direct (h : 2 ≤ n) (l : m ≤ n) (x : Word n) :
    ¬ exposed (stairs (m := m) x) ⟨n-1,by omega⟩ := by
  rintro ⟨i,d⟩
  rw [page_at h l] at d
  simp [page,Ring.stripe,show ¬ n-1 < i.val by omega] at d

theorem hidden (h : 2 ≤ n) (l : m < n) (x : Word n) :
    ∃ t : Line n m, Valid t ∧ visible t = visible (stairs x) ∧
      (t 0).source ≠ (stairs (m := m) x 0).source := by
  let i : Fin n := ⟨m-1,by omega⟩
  let j : Fin n := ⟨m,l⟩
  have ne : j ≠ i := by simp [i,j,Fin.ext_iff]; have := NeZero.pos m; omega
  obtain ⟨y,p⟩ := realizes (twin j (twin i x.data))
  refine ⟨stairs y,staircase h _,?_,?_⟩
  · funext k
    unfold visible
    rw [page_at h l.le,page_at h l.le,readout,readout]
    change view (Ring.stripe true k.val) y.data = view (Ring.stripe true k.val) x.data
    rw [p]
    exact (two_dark (i := i) (by simp [i,Ring.stripe,show ¬ m-1 < k.val by omega])
      (j := j) (by simp [j,Ring.stripe,show ¬ m < k.val by omega]) ne _).1
  · rw [page_at h l.le,page_at h l.le]
    change y.data.source ≠ x.data.source
    rw [p]
    intro e
    have a := congrFun e i
    simp [twin,StillGround.flip,Ne.symm ne] at a

theorem threshold (h : 2 ≤ n) :
    (∀ s t : Line n m, Valid s → Valid t → visible s = visible t →
      (s 0).source = (t 0).source) ↔ n ≤ m := by
  constructor
  · intro k
    by_contra! e
    obtain ⟨t,b,p,d⟩ := hidden h e (sample false (Book.blank false))
    exact d (k _ _ b (staircase h _) p)
  · intro l s t a b e
    exact congrArg World.source (knows_all h l a b e)

end ClockNetwork.Overlap.Stack
