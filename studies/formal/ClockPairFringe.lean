import Formal.ClockSumRule

/-!
For fair writes the paired swap leaves the amplitude unchanged, even
if only the sender exists. Reading the copy alone connects to a faulty
word. No assumption on phases across different positions is used.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Fresh
open Token Circle Program Records

variable {n q : ℕ} [NeZero n] [Fact (2 < n)]

variable (i : ZMod n) (v : Axes) (w : Wall.Index n q → ℂ) {z : Basis n q}

def chorus := sheet (fair _) w

theorem same_factor {x y : Word (graph n) Bool} (e : ∀ j, x j = none ↔ y j = none) :
    factor (fair _) x = factor (fair _) y := by
  apply prod_congr rfl
  intro j _
  simp only [e,fair]

theorem coupled (a : Allowed z) (k : priorCopy i z.2) :
    chorus w (readFlip i (sendFlip i z)) = chorus w z := by
  have d : Allowed (readFlip i (sendFlip i z)) := by
    obtain ⟨t,l,b⟩ := a
    exact ⟨t,l,paired b k⟩
  rw [chorus,sheet,if_pos d,sheet,if_pos a]
  have r : ∀ j, (readFlip i (sendFlip i z)).2 j = none ↔ z.2 j = none := by
    intro j; simp [readFlip,sendFlip]
  rw [same_factor r]
  rfl

theorem unpaired (a : Allowed z) (k : copied i z.2) :
    chorus w (readFlip i z) = 0 := by
  rw [chorus,sheet,if_neg]
  obtain ⟨t,l,b⟩ := a
  rintro ⟨j,u,d⟩
  have eq : t = j := singleton_injective (l.symm.trans u)
  subst j; exact alone i (i+1) b k d

theorem uncopied (a : Allowed z) (r : ¬ copied i z.2) (k : priorCopy i z.2) :
    chorus w (sendFlip i z) = chorus w z := by
  have b : readFlip i (sendFlip i z) = sendFlip i z := by
    have m : ¬ sees (invert i z.2) (i+1) i := fun h => r ((invert_sees ..).mp h)
    rw [readFlip,show (sendFlip i z).2 = invert i z.2 from rfl,absent _ _ m]
    rfl
  rw [← b,coupled i w a k]

theorem matching (a : Allowed z) (k : copied i z.2) :
    polarity (sent z.2 i) * polarity (slot z.2 (i+1) i) = 1 := by
  obtain ⟨_,_,b⟩ := a
  rw [b.honest.contents _ _ k,← sq,sign_sq]

def ratio (x : Word (graph n) Bool) : ℝ :=
  1 - (if copied i x then 1 else 0) + v.c * (if chain i x then 1 else 0) +
    v.s * (if copied i x then 1 else 0)

theorem collapse_term (a : Allowed z) :
    term i v (chorus w) z = ratio i v z.2 * chorus w z := by
  by_cases p : copied i z.2
  · rw [term,if_pos p,matching i a p]
    by_cases k : priorCopy i z.2
    · rw [if_pos k,coupled i w a k]
      simp [ratio,chain,p,k]; ring
    rw [if_neg k,unpaired i w a p]
    simp [ratio,chain,p,k]
  rw [term,if_neg p]
  by_cases k : priorCopy i z.2
  · rw [if_pos k,uncopied i w a p k]
    simp [ratio,chain,p]
  simp [ratio,chain,p,k]

end ClockNetwork.Fresh
