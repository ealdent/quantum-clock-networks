import Formal.ClockGridLawRecovery

/-!
Reflection conjugates the cycles. The cycle with a repeated endpoint is real, so the n−1 remaining imaginary parts suffice to test reflection symmetry.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.GridLaw
open Readout Resonance Register Offset Apparatus Grouped

open ToneRead (spin)
open OddLag (center)
open scoped Real ComplexConjugate
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {p f : X → ℝ} {q g : Y → ℝ} {t : ℝ} {n k : ℕ}
variable {Z : X → ℂ} {W : Y → ℂ} {u v : ℂ}

omit [Fintype X] in
theorem negative (a : Near f t) : Near (-f) t := by
  intro i
  simpa only [Pi.neg_apply,neg_mul,abs_neg] using a i

theorem negate (p f : X → ℝ) : center p (-f) = -(center p f) := by
  funext i
  simp only [center,OddLag.mean,Pi.neg_apply,mul_neg,sum_neg_distrib]
  ring

theorem reflected (p f : X → ℝ) (t : ℝ) (k : ℕ) :
    profile p (-f) t k = conj (profile p f t k) := by
  have w (s : ℝ) : OddLag.wave p (-f) s = conj (OddLag.wave p f s) := by
    rw [← OddLag.negative]
    simp only [OddLag.wave,Pi.neg_apply,neg_mul,mul_neg]
  simp only [profile,cycle,spectrum,w,map_mul]

theorem first_real (s : ∑ i, p i = 1) (f : X → ℝ) (t : ℝ) :
    (profile p f t 0).im = 0 := by
  rw [profile,cycle,normalized s,mul_one,Nat.zero_add,Complex.mul_conj,Complex.ofReal_im]

theorem symmetric (s : ∑ i, p i = 1) (r : ∀ i, 0 ≤ p i) (z : 0 < t)
    (h : 0 < n) (a : Short f t n) (c : Fintype.card X ≤ n) :
    OddLag.Symmetric p (center p f) ↔
      ∀ k, 0 < k → k < n → (profile p f t k).im = 0 := by
  have j : OddLag.Symmetric p (center p f) ↔ Equal p f p (-f) t n := by
    rw [identification s s z r h a (negative (near h a)) (by omega),negate]
    simp only [OddLag.Symmetric,OddLag.mass,funext_iff,Pi.neg_apply,neg_eq_iff_eq_neg]
  rw [j]
  simp only [Equal,reflected,← Complex.conj_eq_iff_im]
  refine ⟨fun w k _ l => (w k l).symm,fun w k l => ?_⟩
  rcases eq_or_ne k 0 with b|b
  · rw [b,Complex.conj_eq_iff_im.mpr (first_real s _ _)]
  exact (w k (Nat.pos_of_ne_zero b) l).symm

end ClockNetwork.GridLaw
