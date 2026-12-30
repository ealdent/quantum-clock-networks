import LatticeGaugeEstimate

/-! # Functions of the lapse controlled by the momentum amplitude -/
noncomputable section
namespace ADM.Quantum.LatticeGauge
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open LatticeLift LatticeReduced LatticeChart
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 800000


theorem mean_rate (b : ℝ) (f : R) : avg ((b • f)^2) = b^2 * avg (f^2) := by
  have he : (b • f)^2 = b^2 • f^2 := by
    apply eval_ext
    intro x
    rw [map_pow,map_smul,map_smul,map_pow,smul_eq_mul,smul_eq_mul,mul_pow]
  rw [he,map_smul,smul_eq_mul]

theorem mean_residual {M : ℝ} (hM : 0 < M) {A : Tensor R}
    (h : ∀ x i j, |eval x (A i j)| ≤ M) (N : R) (t : ℝ) :
    avg (pair (N • residual (t • A)) (N • residual (t • A))) ≤
    (225 * M^2 * t^2) * avg (N^2) := by
  rw [← smul_eq_mul,← map_smul,pair_mul,pair_comm,pair_mul]
  apply compare
  intro x
  rw [map_smul,map_pow,smul_eq_mul,map_mul,map_mul,← mul_assoc,← sq,mul_comm _ (eval x N ^ 2)]
  exact mul_le_mul_of_nonneg_left (pair_bound hM h t x) (sq_nonneg _)

theorem mean_shift (a : ℝ) (N : R) :
    avg (N^2) ≤ 2 * (avg ((N - a • (1:R))^2) + a^2) := by
  have h : 2 * (avg ((N - a • (1:R))^2) + a^2) =
      avg ((2:ℝ) • ((N - a • (1:R))^2 + a^2 • (1:R))) := by
    simp only [map_smul,map_add,smul_eq_mul,avg_one,mul_one]
  rw [h]
  apply compare
  intro x
  simp only [map_pow,map_smul,map_add,map_sub,map_one,smul_eq_mul,mul_one]
  nlinarith [sq_nonneg (eval x N - 2*a)]

theorem absorb {x b a : ℝ} (hsmall : b < 1/4) (hx : 0 ≤ x)
    (h : x ≤ b * (2 * (x+a^2))) : x ≤ 4*b*a^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hsmall.le) hx]

#print axioms mean_rate
#print axioms mean_residual
#print axioms mean_shift
#print axioms absorb

end ADM.Quantum.LatticeGauge
