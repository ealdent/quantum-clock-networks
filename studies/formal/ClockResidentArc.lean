import Formal.ClockResidentCycle

/-! The shift is a single cycle of undated alternatives. A finite
set of edges suffices to telescope from any row to any other. -/
noncomputable section
namespace ClockNetwork.Resident.Ring.Panel
open Finset
variable {n : ℕ} [NeZero n] (h : 2 ≤ n)

include h in
theorem constant {X : Type} (f : Legal n → X) (hf : ∀ a, f (shift a) = f a)
    (a b : Legal n) : f a = f b := by
  classical
  let g := fun x : Mask n => if w : Good x then f ⟨x,w⟩ else f a
  have ok (x : Legal n) : g x.val = f x := dif_pos x.property
  have gl (i : Fin n) (x : Mask n) : g (link i x) = g x := by
    by_cases w : Good x
    · let y : Legal n := ⟨x,w⟩
      obtain ⟨j,hj⟩ := card_eq_one.mp w
      obtain ⟨e,d⟩ := on_fault h x j hj
      by_cases v : gate x i = true
      · rcases (gate_iff h hj i).mp v with rfl | rfl
        · rw [← e]
          exact (ok (shift y)).trans ((hf y).trans (ok y).symm)
        · rw [← d]
          have u := hf (shift.symm y)
          rw [Equiv.apply_symm_apply] at u
          exact (ok (shift.symm y)).trans (u.symm.trans (ok y).symm)
      · simp [link,v]
    · have no : ¬Good (link i x) := by rwa [Good,preserves h]
      simp [g,w,no]
  rw [← ok a,← ok b,connected h g gl a.val a.property,connected h g gl b.val b.property]

def Arc (a b : Legal n) := ∃ S : Finset (Legal n),
  ∀ w : Legal n → ℝ, ∑ v ∈ S, (w v - w (shift v)) = w a - w b

omit [NeZero n] in
theorem empty (a : Legal n) : Arc a a := ⟨∅,by simp⟩

omit [NeZero n] in
theorem extend (a b : Legal n) (t : Arc a b) : Arc a (shift b) := by
  classical
  by_cases e : b = a
  · subst b
    exact ⟨{a},by simp⟩
  obtain ⟨S,k⟩ := t
  have hb : b ∉ S := by
    intro hb
    have v := k (fun j => if j = b then 1 else 0)
    have c (j : Legal n) : shift j = b ↔ j = shift.symm b := Equiv.apply_eq_iff_eq_symm_apply shift
    simp [sum_sub_distrib,c,hb,Ne.symm e] at v
    split at v <;> norm_num at v
  refine ⟨insert b S,fun w => ?_⟩
  rw [sum_insert hb,k]
  ring

include h in
theorem arc (a b : Legal n) : Arc a b := by
  classical
  let m (v : Legal n) : ℝ := if Arc a v then 1 else 0
  have pos (v : Legal n) : 0 ≤ m (shift v) - m v := by
    by_cases t : Arc a v
    · simp [m,t,extend a v t]
    · simp [m,t]; split <;> norm_num
  have z : ∑ v : Legal n, (m (shift v) - m v) = 0 := by
    rw [sum_sub_distrib,Equiv.sum_comp shift m,sub_self]
  have inv (v : Legal n) : m (shift v) = m v :=
    sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun i _ => pos i)).mp z _ (mem_univ v))
  have t := constant h m inv a b
  by_contra k
  simp [m,empty,k] at t

end ClockNetwork.Resident.Ring.Panel
