import SliceTileRow

/-! # Bound each cell contribution in operator norm -/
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

theorem Packets.sq_le (hR : 0 < R) (hu : R ≤ 1) (x : X) :
    ‖P.Z R x‖^2 ≤ (π/R)^3 := by
  have he : ‖P.Z R x‖ ≤ Real.sqrt ((π/R)^3) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [P.norm_sq hR hu, mul_pow,Real.sq_sqrt (by positivity)]
    exact mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (sq_nonneg _)
  exact (sq_le_sq₀ (by positivity) (by positivity)).mpr he |>.trans_eq
    (Real.sq_sqrt (by positivity))

def rate (n : ℕ) (δ : ℝ) := 4 * π^3 * f.D * cost δ n

theorem rate_pos (n : ℕ) (δ : ℝ) : 0 < rate f n δ :=
  mul_pos (mul_pos (by positivity) f.price) (cost_pos _ _)

theorem row_bound (hd : δ ≤ 1) (ht : |t| ≤ 1) (x : X) (e : Edge) :
    ‖row f P δ t x e‖^2 ≤ rate f e.1 δ := by
  unfold row
  calc
    _ ≤ (‖P.Z (radius δ e.1) x‖ * ‖part f e.1 e.2 t‖)^2 := by
      gcongr
      exact ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (π/radius δ e.1)^3 * (4*f.D*size e.1) := by
      rw [mul_pow]
      exact mul_le_mul (P.sq_le (radius_pos _ _) (radius_le hd _) x)
        (part_norm f _ _ ht) (sq_nonneg _) (by have := radius_pos δ e.1; positivity)
    _ = _ := by rw [rate,cost]; ring

theorem rate_summable (hd : 0 < δ) : Summable (fun n => rate f n δ) :=
  (cost_summable hd).mul_left _

theorem rate_bound (hd : 0 < δ) : ∑' n, rate f n δ ≤ 48*π^3*f.D/δ^2 := by
  have hD := f.price
  simp only [rate,tsum_mul_left]
  exact (mul_le_mul_of_nonneg_left (cost_bound hd) (by positivity)).trans_eq (by ring)
#print axioms Packets.sq_le
#print axioms rate_pos
#print axioms row_bound
#print axioms rate_summable
#print axioms rate_bound

end Mesh

end ADM.Slice
