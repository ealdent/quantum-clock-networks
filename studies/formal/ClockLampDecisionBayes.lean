import Formal.ClockPhaseCodeBit

/-!
Optimal fair-prior discrimination after a fixed measurement.
The decoder may randomize separately at every reported outcome.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampDecision
open Readout Resonance Register Offset Apparatus Grouped

variable {A : Type} [Fintype A]

def admissible (d : A → ℝ) := ∀ i, d i ∈ Set.Icc (0:ℝ) 1

def score (p n d : A → ℝ) :=
  (∑ i, (p i*d i + n i*(1-d i)))/2

def optimum (p n : A → ℝ) := (∑ i, max (p i) (n i))/2

def choose (p n : A → ℝ) (i : A) : ℝ := if n i ≤ p i then 1 else 0

theorem bayes (p n : A → ℝ) :
    IsGreatest {s | ∃ d, admissible d ∧ score p n d = s} (optimum p n) := by
  constructor
  · refine ⟨choose p n,?_,?_⟩
    · intro i
      unfold choose
      split <;> simp
    unfold score optimum
    apply congrArg (fun x : ℝ => x/2)
    refine sum_congr rfl fun i _ => ?_
    by_cases h : n i ≤ p i
    · simp [choose,h]
    simp [choose,h,max_eq_right (le_of_not_ge h)]
  rintro _ ⟨d,h,rfl⟩
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine sum_le_sum fun i _ => ?_
  have m := h i
  exact (add_le_add (mul_le_mul_of_nonneg_right (le_max_left (p i) (n i)) m.1)
    (mul_le_mul_of_nonneg_right (le_max_right (p i) (n i)) (sub_nonneg.mpr m.2))).trans_eq
    (by ring)

theorem absolute (p n : A → ℝ) (h : ∑ i, p i = 1) (g : ∑ i, n i = 1) :
    optimum p n = 1/2 + (∑ i, |p i - n i|)/4 := by
  have e (i : A) : max (p i) (n i) = (p i+n i+|p i-n i|)/2 := by
    rcases le_total (p i) (n i) with a|a
    · rw [max_eq_right a,abs_of_nonpos (sub_nonpos.mpr a)]; ring
    rw [max_eq_left a,abs_of_nonneg (sub_nonneg.mpr a)]; ring
  simp only [optimum,e,← sum_div,sum_add_distrib,h,g]
  ring

end ClockNetwork.LampDecision
