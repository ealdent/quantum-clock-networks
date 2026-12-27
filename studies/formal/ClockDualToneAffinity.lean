import Formal.ClockDualToneUpper

/-!
A Bernoulli event has a two-coordinate vector of square
roots. Its inner product with a second event bounds how
well those two events can distinguish their sources.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.DualTone
open Readout Resonance Register Offset Apparatus Grouped

open Real
variable {x r β t v s ε : ℝ} {k : ℤ} {p q : ℕ}
open ClockTrials
variable {u : ℝ} {j f : Bool}
variable {δ : ℝ}
variable {n : ℕ}
variable {a b A B c D : ℝ} {z : ℝ}

def affinity (a b : ℝ) :=
  √a * √b + √(1-a) * √(1-b)

theorem affinity_nonneg (a b : ℝ) : 0 ≤ affinity a b := by
  unfold affinity
  positivity

theorem tradeoff (h : a ∈ Set.Icc (0:ℝ) 1) (k : b ∈ Set.Icc (0:ℝ) 1) :
    affinity a b ^ 2 + (a-b)^2 ≤ 1 := by
  have e := sq_nonneg (√a*√(1-a)-√b*√(1-b))
  rw [sub_sq,mul_pow,mul_pow,sq_sqrt h.1,sq_sqrt k.1,
    sq_sqrt (sub_nonneg.mpr h.2),sq_sqrt (sub_nonneg.mpr k.2)] at e
  rw [affinity,add_sq,mul_pow,mul_pow,sq_sqrt h.1,sq_sqrt k.1,
    sq_sqrt (sub_nonneg.mpr h.2),sq_sqrt (sub_nonneg.mpr k.2)]
  linarith

theorem overlaps (h : a ∈ Set.Icc (0:ℝ) 1) (k : b ∈ Set.Icc (0:ℝ) 1)
    (d : ε ≤ 1/2) (l : 1-ε ≤ a) (m : b ≤ ε) :
    affinity a b ^ 2 ≤ 4*ε*(1-ε) := by
  have e : (1-2*ε)^2 ≤ (a-b)^2 := pow_le_pow_left₀ (by linarith) (by linarith) _
  linarith [tradeoff h k]

theorem roots (x : ℝ) : √(chance x) = |cos (x/2)| ∧ √(1-chance x) = |sin (x/2)| := by
  have l : chance x = cos (x/2)^2 := by rw [chance,cos_sq,mul_div_cancel₀ _ (by norm_num)]; ring
  rw [l,show 1-cos (x/2)^2 = sin (x/2)^2 by linarith [sin_sq_add_cos_sq (x/2)],
    sqrt_sq_eq_abs,sqrt_sq_eq_abs]
  exact ⟨rfl,rfl⟩

theorem cos_angle (x : ℝ) : cos (angle x) = |cos x| := by
  have n : 0 ≤ cos (angle x) := cos_nonneg_of_mem_Icc
    ⟨by linarith [(angle_range x).1,pi_pos],(angle_range x).2⟩
  rw [← abs_of_nonneg n,angle,cos_abs,error,cos_sub_int_mul_pi,abs_mul,
    ← Real.norm_eq_abs,norm_zpow]
  simp

theorem chance_lower (x y : ℝ) :
    cos (angle ((x+y)/2)) ≤ affinity (chance x) (chance y) := by
  rw [cos_angle,add_div,cos_add,affinity,(roots x).1,(roots y).1,(roots x).2,(roots y).2,
    ← abs_mul,← abs_mul]
  exact abs_sub _ _

end ClockNetwork.DualTone
