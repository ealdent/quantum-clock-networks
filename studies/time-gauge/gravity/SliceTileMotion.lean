import SliceTilePlateau
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! # Uniform convergence preserves clock continuity across time cell boundaries -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Mesh
open scoped InnerProduct Real
open Pair LocalAction.Torus
variable {E H K : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {G : ℝ → Op E} {δ r t a R : ℝ} {n : ℕ} {p : ℤ × ℤ} {x y : X}
variable (f : Factors G H) (P : Packets H K)

def sliceGap (δ : ℝ) (x : X) (r t : ℝ) (n : ℕ) :=
  ∑ p ∈ cover n, ‖row f P δ (stamp r) x (n,p) - row f P δ (stamp t) x (n,p)‖^2

theorem cover_zero (δ t : ℝ) (x : X) (h : p ∉ cover n) :
    row f P δ (stamp t) x (n,p) = 0 :=
  row_zero f P _ _ (fun h' => h (strip_le _ _ h'))

theorem cover_energy (δ t : ℝ) (x : X) (n : ℕ) :
    energy f P δ (stamp t) x n =
    ∑ p ∈ cover n, ‖row f P δ (stamp t) x (n,p)‖^2 :=
  tsum_eq_sum fun p hp => by rw [cover_zero f P _ _ _ hp,norm_zero]; norm_num

theorem gap_cont (δ : ℝ) (x : X) (r : ℝ) (n : ℕ) :
    Continuous (fun t => sliceGap f P δ x r t n) :=
  continuous_finset_sum _ (fun p _ =>
    ((continuous_const.sub ((row_cont f P δ x (n,p)).comp stamp_cont)).norm.pow 2))

theorem gap_bound (hu : δ ≤ 1) (x : X) (r t : ℝ) (n : ℕ) :
    ‖sliceGap f P δ x r t n‖ ≤ 784 * rate f n δ := by
  have ha (A B : E →L[ℂ] K) : ‖A - B‖^2 ≤ 2*‖A‖^2 + 2*‖B‖^2 := by
    have hh := (sq_le_sq₀ (norm_nonneg (A-B)) (by positivity)).mpr (norm_sub_le A B)
    nlinarith [sq_nonneg (‖A‖ - ‖B‖)]
  unfold sliceGap
  rw [Real.norm_of_nonneg (Finset.sum_nonneg (fun p _ => sq_nonneg _))]
  apply le_trans (Finset.sum_le_sum fun p _ =>
    ha (row f P δ (stamp r) x (n,p)) (row f P δ (stamp t) x (n,p)))
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    ← cover_energy,← cover_energy]
  linarith only [energy_bound f P hu (stamp_le r) x n,energy_bound f P hu (stamp_le t) x n]

theorem gaps_cont (hd : 0 < δ) (hu : δ ≤ 1) (x : X) (r : ℝ) :
    Continuous (fun t => ∑' n, sliceGap f P δ x r t n) :=
  continuous_tsum (fun n => gap_cont f P δ x r n) ((rate_summable f hd).mul_left 784)
    (fun n t => gap_bound f P hu x r t n)
#print axioms cover_zero
#print axioms cover_energy
#print axioms gap_cont
#print axioms gap_bound
#print axioms gaps_cont

end Mesh

end ADM.Slice
