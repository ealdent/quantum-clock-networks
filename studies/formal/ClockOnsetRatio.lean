import Formal.ClockOnsetPrediction

/-!
A change of branch probabilities cannot create a strict onset.
Only divide at readings where both conditioning events have support.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Onset
open Readout Resonance Register Offset Apparatus Grouped

variable {Λ Δ : Finset ℝ} {p q r s : ℝ → ℝ}

theorem cross (a : Limited Λ p) (b : Limited Λ r)
    (c : Limited Δ q) (d : Limited Δ s) :
    Limited (plusSet Λ Δ) (fun t => p t * s t - r t * q t) :=
  (a.mul d).sub (b.mul c)

theorem ratio {x y : ℝ} (j : x < y) (a : Limited Λ p) (b : Limited Λ r)
    (c : Limited Δ q) (d : Limited Δ s)
    (e : ∀ t ∈ Set.Icc x y, 0 < r t ∧ 0 < s t ∧ p t / r t = q t / s t)
    (u : ℝ) (w : 0 < r u) (v : 0 < s u) : p u / r u = q u / s u := by
  have z : (fun t => p t * s t) = fun t => r t * q t := by
    apply (a.mul d).equal (b.mul c) j
    intro t h
    obtain ⟨l,k,m⟩ := e t h
    rw [mul_comm (r t)]
    exact (div_eq_div_iff l.ne' k.ne').mp m
  rw [div_eq_div_iff w.ne' v.ne',mul_comm (q u)]
  exact congrFun z u

theorem cross_identity {t : ℝ} (a : r t ≠ 0) (b : s t ≠ 0) :
    |p t * s t - r t * q t| = |p t / r t - q t / s t| * |r t| * |s t| := by
  rw [← abs_mul,← abs_mul]
  congr 1
  field_simp

end ClockNetwork.Onset
