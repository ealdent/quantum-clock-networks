import Formal.ClockLampLimitReadout

/-!
Remove the probability assigned to any set of readings on which
the first preparation gives a certain yes and the second a certain
no. These readings contribute no overlap.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampLimit
open Readout Resonance Register Offset Apparatus Grouped

open scoped ComplexConjugate
open FiniteDial LampDecision Selection Reservoir
variable {A : Type} [Fintype A]

variable {q : A → ℝ} {u v : A → ℂ} {w : ℝ}

theorem residual (f : energy q u = w) (g : energy q v = w)
    (r : A → ℝ) (l : ∀ i, r i ≤ q i)
    (h : ∀ i, r i ≠ 0 → Complex.normSq (u i) = 1 ∧ v i = 0) :
    (variation q u v - ∑ i, r i)^2 ≤
      (2*w - ∑ i, r i)^2 - 4*Complex.normSq (inner q u v) := by
  have d := overlap (q-r) u v (fun i => sub_nonneg.mpr (l i))
  have a : energy (q-r) u = w - ∑ i, r i := by
    rw [← f]
    simp only [energy,Pi.sub_apply,sub_mul,sum_sub_distrib]
    congr 1
    apply sum_congr rfl
    intro i _
    by_cases m : r i = 0
    · simp [m]
    rw [(h i m).1,mul_one]
  have c : energy (q-r) v = w := by
    rw [← g]
    apply sum_congr rfl
    intro i _
    by_cases m : r i = 0
    · simp [m]
    simp [(h i m).2]
  have e : inner (q-r) u v = inner q u v := by
    apply sum_congr rfl
    intro i _
    by_cases m : r i = 0
    · simp [m]
    simp [(h i m).2]
  have k : variation (q-r) u v = variation q u v - ∑ i, r i := by
    simp only [variation,Pi.sub_apply,sub_mul,sum_sub_distrib]
    congr 1
    apply sum_congr rfl
    intro i _
    by_cases m : r i = 0
    · simp [m]
    simp [(h i m).1,(h i m).2]
  rw [a,c,e,k,show w - ∑ i, r i + w = 2*w - ∑ i, r i by ring] at d
  exact d

theorem loss {μ p t d : ℝ} (m : 0 < μ) (g : 0 ≤ p) (c : t/2 ≤ μ) (s : μ^2 = w^2-d)
    (r : (t-p)^2 ≤ (2*w-p)^2 - 4*d) :
    t/2 + p * ((w-μ)/(2*μ)) ≤ μ := by
  have z : 0 ≤ 2*μ-t := by linarith
  rw [← mul_div_assoc,← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
  nlinarith only [r,s,mul_nonneg g z,sq_nonneg (2*μ-t)]

end ClockNetwork.LampLimit
