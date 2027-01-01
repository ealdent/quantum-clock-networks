import SliceHorizonOutput

/-! # Sharp binary contrast from the area difference -/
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
variable {c d t u z ε e : ℝ}
variable {w v : Word} {n : ℕ}

/-- Maximum contrast allowed by a bound on the total phase separation. -/
def visibility (r : ℝ) : ℝ := Real.sin (min r π / 2)

theorem visibility_one {r : ℝ} (hr : 0 ≤ r) :
    visibility r = 1 ↔ π ≤ r := by
  constructor
  · intro h
    by_contra! hl
    rw [visibility,min_eq_left hl.le] at h
    have hq := Real.strictMonoOn_sin
      (show r/2 ∈ Set.Icc (-(π/2)) (π/2) by constructor <;> linarith [Real.pi_pos])
      (show π/2 ∈ Set.Icc (-(π/2)) (π/2) by constructor <;> linarith [Real.pi_pos])
      (by linarith : r/2 < π/2)
    rw [h,Real.sin_pi_div_two] at hq
    exact (lt_irrefl _) hq
  intro hl
  rw [visibility,min_eq_right hl,Real.sin_pi_div_two]

theorem sin_ceiling {a r : ℝ} (h : |a| ≤ r/2) : |Real.sin a| ≤ visibility r := by
  unfold visibility
  rcases le_total π r with hs | hs
  · rw [min_eq_right hs,Real.sin_pi_div_two]
    exact Real.abs_sin_le_one _
  rw [min_eq_left hs]
  have h₁ := abs_le.mp h
  rw [abs_le]
  constructor
  · rw [← Real.sin_neg]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) h₁.1
  exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) h₁.2

theorem plus_gap (w v : Word) (a θ φ : ℝ) {r : ℝ}
    (hr : |w.area-v.area| * |θ-φ| ≤ r) :
    |plus w v a θ - plus w v a φ| ≤ visibility r := by
  unfold plus
  rw [← sub_div,add_sub_add_left_eq_sub,Real.cos_sub_cos,sub_sub_sub_cancel_right,
    ← mul_sub,abs_div,abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hd := sin_ceiling (a:=(w.area-v.area)*(θ-φ)/2) (r:=r)
    (by rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]; gcongr)
  rw [mul_assoc,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans hd

theorem Closed.cap (hw : Closed w v) (ha : w.length ≤ n) (hb : v.length ≤ n)
    (a θ φ : ℝ) : |plus w v a θ - plus w v a φ| ≤ visibility (n^2 / 4 * |θ-φ|) := by
  apply plus_gap
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  linarith only [hw.square ha hb]
#print axioms visibility_one
#print axioms sin_ceiling
#print axioms plus_gap
#print axioms Closed.cap

end ADM.Slice.GraphFlux.ProperNormal.Horizon
