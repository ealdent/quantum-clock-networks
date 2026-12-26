import Formal.ClockOverlapThreshold

/-! If two alignments agree at one bank and face opposite ways,
inspect the column at which the first alignment differs next door.
That column separates the alignments for a further n-1 banks. -/
noncomputable section
namespace ClockNetwork.Overlap.Stack
open Wire Resident RingPair
open Resident.Ring (Mask turn Good bad ahead back)
variable {n m : ℕ}

variable [NeZero m] {s t : Line n m} {k : ℕ} {i : Fin n}

theorem first_flip (h : 2 ≤ n) (a : Valid s) (p : mark s k i) (j : ℕ)
    (r : k+(j+1) < m) (u : j+1 < n) :
    (bank s k).flags i ≠ (bank s (k+(j+1))).flags i := by
  induction j with
  | zero => exact p
  | succ j ih =>
    have e : (bank s (k+(j+1))).flags i = (bank s (k+(j+1)+1)).flags i := by
      by_contra d
      have t := once h a p (j := j+1) d r (by omega)
      omega
    rw [← Nat.add_assoc k (j+1) 1,← e]
    exact ih (by omega) (by omega)

theorem opposite_mark (h : 2 ≤ n) (a : Valid s) (b : Valid t) (u : k+1 < m)
    (e : bank s k = bank t k) (d : label s ≠ label t) (p : mark s k i) :
    mark t k (offset (label t) i) := by
  have f : face (n := n) (label t) = (face (label s)).symm := by
    cases y : label s <;> cases z : label t <;> first | rfl | exact (d (y.trans z.symm)).elim
  have q : (bank s (k+1)).flags i ≠ (bank t k).flags i := by rw [← e]; exact Ne.symm p
  have w := moved (label t) q
  have r : face (label t) (bank s (k+1)) = bank t k := by
    rw [adjacent h a u,f,Equiv.symm_apply_apply,e]
  rw [r,← adjacent h b u] at w
  exact w

theorem other_column (h : 2 ≤ n) (b : Valid t) (p : mark t k (offset (label t) i))
    (j : ℕ) (r : k+j < m) (u : j < n) :
    (bank t k).flags i = (bank t (k+j)).flags i := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have d := progression h b p j r
    have e : i ≠ (offset (label t))^[j] (offset (label t) i) := by
      intro eq
      have t := separate (label t) i (show 0 < n by omega) u eq
      omega
    exact (ih (by omega) (by omega)).trans
      (RingPair.unique h (Ne.symm e) (b.pairs (k+j) r) d)

theorem nearby (h : 2 ≤ n) (a : Valid s) (b : Valid t) {j : ℕ}
    (u : j < m) (o : k < j) (r : j-k < n)
    (e : bank s k = bank t k) (f : bank s j = bank t j) : s = t := by
  by_cases y : label s = label t
  · exact rigid h a b y ⟨k,by omega⟩ (by simpa [bank,show k < m by omega] using e)
  obtain ⟨i,p⟩ := occurs h a (k := k) (by omega)
  have d := opposite_mark h a b (by omega) e y p
  have q := other_column h b d (j-k) (by omega) r
  have z := first_flip h a p (j-k-1) (by omega) (by omega)
  rw [show k+(j-k) = j by omega] at q
  rw [show k+(j-k-1+1) = j by omega,e,f] at z
  exact (z q).elim

theorem any_two (h : 2 ≤ n) (l : m ≤ n) (a : Valid s) (b : Valid t)
    {j k : Fin m} (ne : j ≠ k) (u : s j = t j) (v : s k = t k) : s = t := by
  have d : j.val ≠ k.val := fun e => ne (Fin.ext e)
  have p : bank s j = bank t j := by simpa using u
  have q : bank s k = bank t k := by simpa using v
  rcases lt_or_gt_of_ne d with e|e
  · exact nearby h a b k.isLt e (by omega) p q
  · exact nearby h a b j.isLt e (by omega) q p

end ClockNetwork.Overlap.Stack
