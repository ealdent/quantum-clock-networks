import Formal.ClockLampProfileDivide

/-!
All corrections enter one reserved bin. Exact cancellation
fixes the value there once every other bin has the requested
difference. The correction cannot lower the full-label score.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampProfile
open Readout Resonance Register Offset Apparatus Grouped

open LampOrder LampOrbit LampLimit LampCut FiniteDial Spectrum Storage
variable {I J A Y : Type} [Fintype I] [Fintype J] [Fintype A] [Fintype Y]

open LampFrame
def bin (c : J) : (A × J) ⊕ Y → J := Sum.elim Prod.snd (fun _ => c)

variable (x : A → ℝ) (y : J → A → ℝ) (l m : Draw J) (s : ℝ)
variable (r : (A × J) ⊕ Y → ℝ)

def Carries := ∀ i j, r (.inl (i,j)) = flux x (y j) l m j s i

theorem select [DecidableEq J] {c j : J} (h : j ≠ c) :
    collect (bin c) r j = ∑ i, r (.inl (i,j)) := by
  simp [collect,sum_filter,Fintype.sum_sum_type,Fintype.sum_prod_type,bin,Ne.symm h]

variable (q : Carries x y l m s r)
include q
theorem realize [DecidableEq J] {v : J → ℝ} (c : J)
    (b : ∑ i, r i = 0) (z : ∑ i, v i = 0)
    (h : ∀ j, j ≠ c → l.prob j * (s * high x (y j)) +
      m.prob j * (s * low x (y j)) = v j) : collect (bin c) r = v := by
  refine missing c ?_ (fun j d => ?_)
  · rw [preserves,b,z]
  rw [select r d,← h j d,← net]
  exact sum_congr rfl fun i _ => q i j

theorem retain {p : ℝ} (h : ∀ j, p ≤ s * high x (y j) ∧ p ≤ -(s * low x (y j))) :
    p ≤ amount r := by
  have a (j : J) : (l.prob j+m.prob j)*p ≤ ∑ i, |r (.inl (i,j))| := by
    unfold Carries at q
    simp only [q]
    exact throughput x _ l m j s (h j).1 (h j).2
  have f := sum_le_sum (s:=univ) (fun j _ => a j)
  rw [← sum_mul,sum_add_distrib,l.total,m.total,sum_comm] at f
  rw [amount,Fintype.sum_sum_type,Fintype.sum_prod_type]
  exact le_div_iff₀ (by norm_num : (0:ℝ) < 2) |>.mpr
    ((show p*2 ≤ _ from by rw [mul_comm,← one_add_one_eq_two]; exact f).trans
      (le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _)))

end ClockNetwork.LampProfile
