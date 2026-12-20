import Formal.ClockDualToneRadius

/-!
At quarter-cycle calibration, even denominators permit
an exact common reflection. Odd denominators leave a
mismatch of π divided by twice the height p+q.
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

theorem angle_zero (x : ℝ) : angle x = 0 ↔ ∃ k : ℤ, k*π = x := by
  constructor
  · intro b
    exact ⟨step x,(sub_eq_zero.mp (abs_eq_zero.mp b)).symm⟩
  rintro ⟨n,h⟩
  exact le_antisymm ((nearest x n).trans_eq (by rw [h,sub_self,abs_zero])) (angle_range _).1

theorem even (g : Even q) (p : ℕ) : radius p q (π/2) = 0 := by
  have y : angle (q*(π/2)) = 0 := by
    obtain ⟨k,rfl⟩ := g
    refine (angle_zero _).mpr ⟨k,?_⟩
    push_cast
    ring
  rw [radius,y,zero_div]

theorem odd (g : Odd q) (p : ℕ) :
    radius p q (π/2) = π/(2*((p:ℝ)+q)) := by
  have b : angle (q*(π/2)) = π/2 := by
    have w : |sin (q*(π/2))| = 1 := by
      obtain ⟨n,rfl⟩ := g
      rw [show ↑(2*n+1)*(π/2) = π/2 + (n:ℤ)*π by push_cast; ring,
        sin_add_int_mul_pi, sin_pi_div_two,mul_one,← Real.norm_eq_abs,norm_zpow]
      simp
    have l := angle_range (q*(π/2))
    exact strictMonoOn_sin.injOn ⟨by linarith [l.1,pi_pos],l.2⟩
      ⟨by linarith [pi_pos],le_rfl⟩ (by rw [value,w,sin_pi_div_two])
  rw [radius,b,div_div]

theorem quadrature (b : 0 < p) (d : 0 < q) (h : p.Coprime q) (e : 0 ≤ ε) :
    Robust ((p:ℝ)/q) (π/2) ε ↔
      Odd q ∧ ε < sin (π/(2*((p:ℝ)+q)))/2 := by
  rw [(rational h d (π/2)).robust (by positivity)]
  rcases Nat.even_or_odd q with z | z
  · rw [even z,sin_zero]
    simp only [← Nat.not_even_iff_odd,z,not_true_eq_false,false_and,iff_false,not_lt]
    exact mul_nonneg (by norm_num) e
  simp only [odd z,z,true_and]
  exact (lt_div_iff₀' (by norm_num)).symm

end ClockNetwork.DualTone
