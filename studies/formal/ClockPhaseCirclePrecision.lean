import Formal.ClockPhaseCircleSine

/-!
The regular-polygon constant approaches 2/π strictly from below. Its leading finite-size deficit is π/(6m²).
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PhaseCircle
open Readout Resonance Register Offset Apparatus Grouped

open Real
open BandClock (node tick)
open scoped ComplexConjugate
variable {I J : Type} [Fintype I] [Fintype J]
variable {w a : I → ℝ} {z : ℝ} {m n k : ℕ} {x u t : ℝ}
variable {v b : J → ℝ}
open Filter Topology


def scaled (m : ℕ) := (m:ℝ)^2 * (2/π - constant m)

theorem convert_scale (p : 0 < m) :
    scaled m * sin (half m) = 2*(m:ℝ)^2 / π * remainder (half m) := by
  have h := sine p
  rw [scaled,constant,cot_eq_cos_div_sin,remainder]
  have r : 2*(m:ℝ)*half m = π := by unfold half;field_simp
  field_simp
  nlinarith [congrArg (fun t => t * cos (half m)) r]

theorem scales (p : 0 < m) :
    π/6 ≤ scaled m ∧ scaled m * cos (half m) ≤ π/6 := by
  obtain ⟨a,b⟩ := angle p
  have g := sine p
  have q : 0 < 2*(m:ℝ)^2 / π := by positivity
  have h : 2*(m:ℝ)^2 / π * (half m^2/3) = π/6 := by
    rw [half];field_simp;ring
  have k := cos_nonneg_of_mem_Icc (show half m ∈ Set.Icc (-(π/2)) (π/2) from
    ⟨by linarith only [a,pi_pos],b⟩)
  constructor
  · apply le_of_mul_le_mul_right _ g
    rw [convert_scale p,← h,mul_assoc]
    exact mul_le_mul_of_nonneg_left (tight_lower a.le b) q.le
  apply le_of_mul_le_mul_right _ g
  rw [mul_right_comm,convert_scale p,← h,mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ q.le
  have l := mul_le_mul_of_nonneg_right (tight_upper a.le b) k
  have j := first_order a.le b
  unfold remainder at j
  exact l.trans (by nlinarith only [mul_nonneg (sq_nonneg (half m)) j])

theorem below (p : 0 < m) : constant m < 2/π := by
  have g := lt_of_lt_of_le (by positivity : 0 < π/6) (scales p).1
  exact sub_pos.mp (pos_of_mul_pos_right g (sq_nonneg _))

end ClockNetwork.PhaseCircle
