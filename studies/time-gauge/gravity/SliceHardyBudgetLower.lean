import SliceHardyBudgetUpper
import SliceHardyBudgetSeparation
import SliceHardyCostSpread

/-! # Joint restrictions on energy spread, duration, and the two spectral edges -/
noncomputable section
namespace ADM.Slice.Hardy
open Filter Set MeasureTheory Gowdy.Weyl GroupLaw
open scoped Topology InnerProductSpace ComplexConjugate BoundedContinuousFunction
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1300000
open Quantum.TorusAtlas (Atlas)
open Quantum.Motion (Launch)
variable {δ T s c a ε p : ℝ} {u : Atlas s c} {j : Fin 5}
  {γ : ℝ → Quantum.TorusAtlas.State}
variable (q : Launch u a j p T ε γ)

variable {l h : ℝ}

/-- At least this much frequency spread is required, even if only the two
endpoints meet the rate requirement. -/
theorem spread_needed {x : ↥(GroupLaw.domain flow)} (hn : ‖x.val‖ = 1)
    (hr : δ * Quantum.Motion.Readout.speed u a j p * (T/2) ≤
      Family.probability q (embed x.val) (T/4) - Family.probability q (embed x.val) (-(T/4))) :
    δ/8 ≤ T * energySpread x :=
  rate_cost_defect q hn hr (energyMean x)

/-- Quantitative exclusion of both edges. Every band-limited input has a
strong generator value, so the bound assumes spectral support alone. -/
theorem edge_cost {x : Space} (hn : ‖x‖ = 1)
    (hp : Shift.Supported (Icc l h) (fourier (embed x)))
    (hδ : 0 < δ)
    (hr : δ * Quantum.Motion.Readout.speed u a j p * (T/2) ≤
      Family.probability q (embed x) (T/4) - Family.probability q (embed x) (-(T/4))) :
    let y : ↥(GroupLaw.domain flow) := ⟨x,band_domain hp⟩
    (δ/8)^2 < (T * (energyMean y - l)) * (T * (h - energyMean y)) ∧
    δ/4 < T * (h-l) := by
  intro y
  have hd := spread_needed q (x := y) hn hr
  constructor
  · refine (pow_le_pow_left₀ (by positivity) hd 2).trans_lt ?_
    rw [mul_pow]
    exact (mul_lt_mul_of_pos_left (band_variance y hn hp)
      (sq_pos_of_pos q.duration)).trans_eq (by ring)
  linarith only [hd,mul_lt_mul_of_pos_left (band_spread y hn hp) q.duration]

include q in
theorem tracking_cost (x : ↥(GroupLaw.domain flow)) (hn : ‖x.val‖ = 1)
    (hδ : δ < 1) (ht : Tracks δ T x.val) :
    (1-δ)^2 / 256 ≤ T * energyMean x ∧ (1-δ)/8 ≤ T * energySpread x := by
  have h := show |T/4| ≤ T/4 from (abs_of_pos (by linarith [q.duration])).le
  have hh := ht q (-(T/4)) (T/4) (by rw [abs_neg]; exact h) h (by linarith [q.duration])
  rw [show T/4 - -(T/4) = T/2 by ring] at hh
  exact ⟨rate_cost q (x := x) hn (sub_pos.mpr hδ) hh,spread_needed q (x := x) hn hh⟩

#print axioms spread_needed
#print axioms edge_cost
#print axioms tracking_cost

end ADM.Slice.Hardy
