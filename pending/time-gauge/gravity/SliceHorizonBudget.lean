import SliceHorizonLaw

/-! # Necessary adaptive budget and sufficient margin on expanding slices -/
noncomputable section
namespace ADM.Slice.GraphFlux.ProperNormal.Horizon
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open TorusSpace
open Quantum
open Quantum.LatticeTT (Lattice turn freq pol pol_pair pol_tt turn_skew turn_twice
  freq_pos freq_sq orthogonalPartner)
open scoped Real
set_option maxRecDepth 3500
open HJ.Flow
open Tidal.Fock (Space ground embed ground_norm)
variable {c d t u z y ε e : ℝ}
open Osgood.Quadratic.Canonical.Trials
variable {n : ℕ}

/-- Every finite classical decision tree using these binary laws on
    fresh trials, including randomization, obeys the scale-squared bound. -/
theorem adaptive_lower (hc : 0 < hubble c) (hu : 0 < u)
    (P : Policy (Menu c) n) (he : 0 < e) (hf : e ≤ 1/4)
    (ha : 1 - e ≤ result (law c t) P) (hb : result (law c (t+u)) P ≤ e) :
    size c t ^ 2 * Real.log (1/e) ≤ 16 * n * lag c u ^ 2 := by
  have hs := size_pos c t
  have h := policy_cost (law_range hc (t+u)) (law_close hc t hu) P he hf ha hb
  apply (mul_le_mul_of_nonneg_left h (sq_nonneg (size c t))).trans_eq
  field_simp
  ring

theorem enough {a b δ : ℝ} (hc : 0 < hubble c) (hu : 0 < u)
    (hd : δ ≤ sensitivity * (lag c u / size c t) / 4)
    (h : sensitivity * (lag c u / size c t) ≤ b-a)
    (hn : 8 * size c t ^ 2 * Real.log (4/e) ≤ n * sensitivity^2 * lag c u ^ 2) :
    δ < |a-b|/2 ∧ Real.log (4/e) ≤ 2 * n * (|a-b|/2-δ)^2 := by
  have hs := size_pos c t
  have hp := lag_pos hc hu
  have hg := sensitivity_pos
  have hb : 0 < sensitivity * (lag c u / size c t) / 4 := by positivity
  rw [abs_sub_comm,abs_of_pos (show 0 < b-a by linarith only [h,hb])]
  have hl : sensitivity * (lag c u / size c t) / 4 ≤ (b-a)/2-δ := by linarith only [h,hd]
  refine ⟨by linarith only [hb,hl],?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.le hl 2)
    (by positivity : 0 ≤ 2*(n:ℝ)))
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 8 * size c t^2)
  rw [← mul_assoc]
  refine hn.trans_eq ?_
  field_simp
  ring
#print axioms adaptive_lower
#print axioms enough

end ADM.Slice.GraphFlux.ProperNormal.Horizon
