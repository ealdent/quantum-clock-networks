import ClockFlow.SectorLift

/-! Joint sign basis of the recovered switches. Only the all-positive
word is excluded by the ground-space constraint. -/
noncomputable section
namespace ClockFlow.Rungs
open Matrix Finset
open scoped ComplexConjugate
variable {n : ℕ}

def emptyWord (n : ℕ) : Register n := fun _ => false

def word (s : Register n) (i : Fin (2^n)) :=
  ∏ k, signMatrix (bits n i k) (s k)

theorem word_zero (i : Fin (2^n)) : word (emptyWord n) i = 1 := by
  simp [word,emptyWord,signMatrix]

theorem word_dual (s t : Register n) :
    ∑ i, conj (word s i)*word t i = if s=t then (2:ℂ)^n else 0 := by
  have b (k : Fin n) : ∑ x, conj (signMatrix x (s k))*signMatrix x (t k) =
      if s k=t k then 2 else 0 := by
    cases s k <;> cases t k <;> norm_num [signMatrix]
  have g := Fintype.prod_sum (κ := fun _ : Fin n => Bool)
    (fun k x => conj (signMatrix x (s k))*signMatrix x (t k))
  simp only [b] at g
  rw [← Equiv.sum_comp (bits n).symm (fun i => conj (word s i)*word t i)]
  simp only [word,Equiv.apply_symm_apply,map_prod,← prod_mul_distrib]
  rw [← g]
  by_cases e : s=t
  · simp [e]
  obtain ⟨k,h⟩ : ∃ k, s k≠t k := by
    by_contra! w; exact e (funext w)
  rw [if_neg e]
  exact prod_eq_zero (mem_univ k) (if_neg h)

theorem word_sector (s : Register n) :
    flat (2^n) *ᵥ word s = if s=emptyWord n then word s else 0 := by
  have e := word_dual (emptyWord n) s
  simp only [word_zero,map_one,one_mul] at e
  funext j
  rw [mulVec,dotProduct]
  simp only [flat,of_apply,← mul_sum,e]
  by_cases a : s=emptyWord n
  · rw [a]
    simp [word_zero]
  simp [a,Ne.symm a]

def exceptBit (s : Register n) (k : Fin n) (i : Fin (2^n)) :=
  ∏ j ∈ univ.erase k, signMatrix (bits n i j) (s j)

theorem word_at (s : Register n) (k : Fin n) (i : Fin (2^n)) :
    word s i = signMatrix (splitBit k i).1 (s k) * exceptBit s k i :=
  (mul_prod_erase univ (fun j => signMatrix (bits n i j) (s j)) (mem_univ k)).symm

theorem word_update (s : Register n) (k : Fin n) (i : Fin (2^n)) (b : Bool) :
    word (Function.update s k b) i = signMatrix (splitBit k i).1 b * exceptBit s k i := by
  rw [word_at _ k, Function.update_self]
  congr 1
  exact prod_congr rfl fun j h => by rw [Function.update_of_ne (mem_erase.mp h).1]

theorem word_flip (s : Register n) (k : Fin n) (i : Fin (2^n)) :
    word s (bitMate k i) = signMatrix (!(splitBit k i).1) (s k) * exceptBit s k i := by
  rw [word_at _ k,flip_register]
  congr 1
  exact prod_congr rfl fun j h => by rw [flip_bits,if_neg (Ne.symm (mem_erase.mp h).1)]

end ClockFlow.Rungs
