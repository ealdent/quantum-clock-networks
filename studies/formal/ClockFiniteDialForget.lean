import Formal.ClockFiniteDialWindow

/-!
Forgetting the time stamp leaves the system marginal on every input.
The clock labels have positive weight and may be translated together.
These two facts let us place a known branch at zero.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FiniteDial
open Readout Resonance Register Offset Apparatus Grouped

variable {I A : Type} [Fintype A] {E : I → ℝ} {a : ℝ} (R : Rule E a A)

open Stationary Witness
namespace Rule

theorem translated_zero (r : ℝ) (i j : I) (d : i ≠ j) :
    ∑ k, (R.prob k:ℂ) * rotation (a*(E i-E j)) (R.time k+r) = 0 := by
  simp only [rotation_add,← mul_assoc,← sum_mul,R.zero i j d,zero_mul]

def translated (r : ℝ) : Rule E a A where
  time k := R.time k + r
  prob := R.prob
  positive := R.positive
  total := R.total
  zero := R.translated_zero r

theorem heavy {n : ℕ} (h : Fintype.card A ≤ n) :
    ∃ k, 1 ≤ (n:ℝ)*R.prob k := by
  have z : (univ : Finset A).Nonempty := by
    by_contra! g
    have v := R.total
    rw [Finset.not_nonempty_iff_eq_empty.mp g,sum_empty] at v
    exact zero_ne_one v
  obtain ⟨k,_,w⟩ := exists_max_image univ R.prob z
  have p := sum_le_sum w
  rw [R.total,sum_const,card_univ,nsmul_eq_mul] at p
  exact ⟨k,p.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (R.positive k).le)⟩

variable [Fintype I] {X : Type} [Fintype X]
theorem forget (b : ℝ) (M : Operator X) (u : X × I → ℂ) :
    ∑ k, R.prob k * mean M (R.slice b k u) = mean (joined M 0) u := by
  have h := congrArg Complex.re (R.parseval b u (joined M 0 u))
  simpa only [slice,Stationary.left,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,mean] using h
end Rule

end ClockNetwork.FiniteDial
