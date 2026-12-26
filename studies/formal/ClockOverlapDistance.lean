import Formal.ClockOverlapRecurrence

/-! At most one agreement per block of n banks. Opposite directions
attain the bound by sharing their bank at the edge of the line.
The count is a maximum over all pairs, independent of amplitudes. -/
noncomputable section
namespace ClockNetwork.Overlap.Stack
open Wire Resident RingPair
open Resident.Ring (Mask turn Good bad ahead back)
variable {n m : ℕ}

open Finset MatrixTest Classical
variable [NeZero m] {s t : Line n m}

def blocks (n m : ℕ) := (m-1)/n + 1
def sharedBanks (s t : Line n m) := univ.filter fun i => s i = t i

theorem agreement_limit (h : 2 ≤ n) (a : Valid s) (b : Valid t) (d : s ≠ t) :
    (sharedBanks s t).card ≤ blocks n m := by
  have u : 0 < n := by omega
  rw [← card_range (blocks n m)]
  apply card_le_card_of_injOn fun i : Fin m => i.val/n
  · intro i _
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
  intro i p j q e
  have hi : bank s i = bank t i := by simpa using (mem_filter.mp p).2
  have hj : bank s j = bank t j := by simpa using (mem_filter.mp q).2
  change i.val/n = j.val/n at e
  have v := Nat.div_add_mod i.val n
  rw [e] at v
  have w := Nat.div_add_mod j.val n
  have x := Nat.mod_lt i.val u
  have y := Nat.mod_lt j.val u
  rcases lt_trichotomy i.val j.val with g|g|g
  · exact (d (nearby h a b j.isLt g (by omega) hi hj)).elim
  · exact Fin.ext g
  · exact (d (nearby h a b i.isLt g (by omega) hj hi)).elim

theorem revisit (h : 2 ≤ n) (a : Valid s) (b : Valid t) (e : s 0 = t 0)
    (k : ℕ) (q : k*n < m) : bank s (k*n) = bank t (k*n) := by
  induction k with
  | zero => simpa [bank,NeZero.pos m] using e
  | succ k ih =>
    rw [Nat.succ_mul] at q ⊢
    rw [repeat_bank h a q,repeat_bank h b q,ih (by omega)]

theorem exact_count (h : 2 ≤ n) (a : Valid s) (b : Valid t) (e : s 0 = t 0) (d : s ≠ t) :
    (sharedBanks s t).card = blocks n m := by
  refine le_antisymm (agreement_limit h a b d) ?_
  have p (i : Fin (blocks n m)) : i.val*n < m := by
    have u : i.val ≤ (m-1)/n := Nat.le_of_lt_succ i.isLt
    have v := (Nat.le_div_iff_mul_le (by omega : 0 < n)).mp u
    have := NeZero.pos m
    omega
  rw [← Fintype.card_fin (blocks n m),← card_univ]
  apply card_le_card_of_injOn fun i : Fin (blocks n m) => (⟨i.val*n,p i⟩ : Fin m)
  · intro i _
    exact mem_filter.mpr ⟨mem_univ _,by simpa [bank,p i] using revisit h a b e i (p i)⟩
  · intro i _ j _ eq
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega : 0 < n) (congrArg Fin.val eq))

theorem no_coupling (h : 2 ≤ n) {S : Finset (Fin m)}
    (small : S.card + blocks n m < m)
    {A : Op (Line n m)} (locality : OnBanks S A) : Sparse A := by
  intro s t a b d
  by_contra e
  have q : Sᶜ ⊆ sharedBanks s t := fun i w =>
    mem_filter.mpr ⟨mem_univ _,locality s t e i (mem_compl.mp w)⟩
  have v := (card_le_card q).trans (agreement_limit h a b d)
  rw [card_compl,Fintype.card_fin] at v
  omega

/-- Exactly how many banks an interaction must touch to have any
off-diagonal matrix element on the allowed configurations. -/
theorem tight (h : 2 ≤ n) (l : 2 ≤ m) {x : Word n} (g : Good x.flags) :
    ∃ S : Finset (Fin m), S.card = m - blocks n m ∧
      ∃ A : Op (Line n m), Hermitian A ∧ OnBanks S A ∧ ¬ Sparse A := by
  obtain ⟨s,t,a,b,d,u,v,_⟩ := sharp h l 0 g
  have c := exact_count h a b (u.trans v.symm) d
  let S := (sharedBanks s t)ᶜ
  have e : Outside S s t := by
    intro j p
    simpa [S,sharedBanks] using p
  exact ⟨S,by rw [show S = (sharedBanks s t)ᶜ from rfl,card_compl,Fintype.card_fin,c],
    enough a b d e⟩

end ClockNetwork.Overlap.Stack
