import Formal.ClockResidentFactor

/-! Count the visible signs producing a proposed label, one factor of
two for each dark flag. Every label is compatible with the full mask. -/
noncomputable section
namespace ClockNetwork.Resident.Ring.Label
open Finset
variable {n : ℕ}

def copies (a s : Mask n) : ℕ :=
  ∏ i, if a i then 1 else if s i then 0 else 2

theorem count_signs (a s : Mask n) :
    (∑ t : Mask n, if keep a t = s then 1 else 0 : ℕ) = copies a s := by
  let w (i : Fin n) (t : Bool) : ℕ := if (a i && t) = s i then 1 else 0
  have e (t : Mask n) : (if keep a t = s then 1 else 0 : ℕ) = ∏ i, w i (t i) := by
    by_cases k : keep a t = s
    · subst s
      simp [w,keep]
    · rw [if_neg k]
      obtain ⟨i,hi⟩ := Function.ne_iff.mp k
      exact (prod_eq_zero (mem_univ i) (show w i (t i) = 0 from if_neg hi)).symm
  simp only [e]
  rw [← Fintype.prod_sum w]
  exact prod_congr rfl fun i _ => by cases k : a i <;> cases d : s i <;> simp [w,k,d]

theorem possible (a s : Mask n) (h : sub s a) : copies a s = 2^(n-depth a) := by
  have e (i : Fin n) : (if a i then 1 else if s i then 0 else 2 : ℕ) =
      2^(if a i then (0:ℕ) else 1) := by
    cases k : a i
    · have d : s i = false := by
        cases t : s i
        · rfl
        · exact absurd (h i t) (by simp [k])
      simp [d]
    · simp
  have v : (∑ i : Fin n, if a i then (0:ℕ) else 1) + depth a = n := by
    rw [depth,← sum_add_distrib]
    have p (i : Fin n) : ((if a i then 0 else 1) + if a i then 1 else 0 : ℕ) = 1 := by
      cases a i <;> rfl
    simp [p]
  simp only [copies,e,prod_pow_eq_pow_sum]
  congr 1
  omega

theorem impossible (a s : Mask n) (h : ¬ sub s a) : copies a s = 0 := by
  unfold sub at h
  push Not at h
  obtain ⟨i,p,k⟩ := h
  exact prod_eq_zero (mem_univ i) (by simp [p,k])

variable [NeZero n]
abbrev Task (n : ℕ) := Legal n → Legal n → Bool

def tally (win : Task n) (s : Mask n) (b : Legal n) :=
  ∑ a : Legal n, if win a b then copies a.val s else 0

theorem group (win : Task n) (s : Mask n) (b : Legal n) :
    (∑ w : Word n, if label w = s ∧ win w.1 b then 1 else 0 : ℕ) = tally win s b := by
  rw [Fintype.sum_prod_type,tally]
  refine sum_congr rfl fun a _ => ?_
  cases k : win a b
  · simp [k]
  · simpa [k,label] using count_signs a.val s

theorem words : Fintype.card (Word n) = 2*n*2^n := by
  simp [Word,count,Mask,StillGround.Cube]

end ClockNetwork.Resident.Ring.Label
