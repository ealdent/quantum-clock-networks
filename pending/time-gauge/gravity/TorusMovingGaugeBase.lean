import TorusMotionGauge

/-! # Exact weighted kinetic comparison at a spatially varying reference metric

The correction is algebraic in the local inverse metric. Its divergence need
not vanish. Every derivative of the arbitrary spatial weight is retained.
-/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter Set
open scoped Topology
open TorusSpace Wheeler
open LatticeLift (kin kin_add_left kin_add_right kin_scale_right)
open TorusStaticKin (lap hess correction reduce correction_pair kin_swap reduce_trace lap_add)
open TorusLapse (Cap)
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1100000

variable {z : Q} {B A : Tensor R} {f w : R} {η ε : ℝ}

theorem weighted_kin_pair (z : Q) (w : R) (B : Tensor R) (f : R) :
    avg (w * kin (g z).q B (gaugePart z f)) =
      (1/2:ℝ) * avg (dot (divT chart (w • B)) (grad chart f)) := by
  rw [gaugePart,kin_scale_right,correction_pair,mul_smul_comm,mul_neg w (pair B (hess f)),← scale_pair,
    map_smul,map_neg,smul_eq_mul,gauge_hess_parts,neg_neg]

/-- Exact polarisation. Both divergences act on the product with the weight. -/
theorem weighted_kin (z : Q) (w : R) (B : Tensor R) (f : R) :
    avg (w * kin (g z).q B B) =
      avg (w * kin (g z).q (reduce (g z).b B f) (reduce (g z).b B f)) +
      avg (dot (divT chart (w • B)) (grad chart f)) -
      (1/2:ℝ)*avg (dot (divT chart (w • gaugePart z f)) (grad chart f)) := by
  let U := reduce (g z).b B f
  let D := gaugePart z f
  have h : kin (g z).q B B =
      kin (g z).q U U + kin (g z).q B D + kin (g z).q B D - kin (g z).q D D := by
    have e : U + D = B := gauge_split z B f
    rw [← e,kin_add_left,kin_add_left,kin_add_right,kin_add_right,kin_swap z D U]
    abel
  rw [h,mul_sub,mul_add,mul_add,map_sub,map_add,map_add,weighted_kin_pair,
    weighted_kin_pair z w D f]
  change _ = avg (w * kin (g z).q U U) + _ - (1/2:ℝ)*avg (dot (divT chart (w • D)) _)
  ring

theorem weighted_metric (hb : ∀ x, Cap x ((g z).q - delta) (1/256000))
    (hw : ∀ x, eval x w ∈ Icc (1/2:ℝ) 2) (A : Tensor R) :
    M A ^ 2 / 8 - L (pair (g z).q A)^2 ≤ avg (w * kin (g z).q A A) ∧
    avg (w * kin (g z).q A A) ≤ 8 * M A ^ 2 := by
  have lower : avg ((1/8:ℝ) • pair A A - pair (g z).q A * pair (g z).q A) ≤
      avg (w * kin (g z).q A A) := by
    apply LatticeGauge.compare
    intro x
    have hx := TorusStaticKin.metric_lower z A x
      (gauge_rows (m:=1/64000) (by norm_num) (gauge_inverse hb) x)
    have hv := Chern.metric_norm_nonneg z A x
    simp only [kin,map_mul,map_sub,map_smul,smul_eq_mul,
      show eval x (half R) = 1/2 from rfl]
    linarith only [hx,mul_le_mul_of_nonneg_right (hw x).1 hv,
      mul_le_mul_of_nonneg_right (hw x).2 (sq_nonneg (eval x (pair (g z).q A)))]
  have upper : avg (w * kin (g z).q A A) ≤ avg ((8:ℝ) • pair A A) := by
    apply LatticeGauge.compare
    intro x
    have hx := TorusStaticKin.both_upper (g z).sq A x
      (gauge_rows (m:=1/256000) (by norm_num) hb x)
    have hv := Chern.metric_norm_nonneg z A x
    have hw0 : 0 ≤ eval x w := le_trans (by norm_num) (hw x).1
    rw [kin,map_mul,map_sub,map_mul,map_mul,map_smul,smul_eq_mul,
      show eval x (half R) = 1/2 from rfl]
    linarith only [hx,mul_le_mul_of_nonneg_right (hw x).2 hv,
      mul_nonneg hw0 (sq_nonneg (eval x (pair (g z).q A)))]
  rw [map_sub,map_smul,smul_eq_mul,← M_sq,← L_sq] at lower
  rw [map_smul,smul_eq_mul,← M_sq] at upper
  exact ⟨by linarith only [lower],upper⟩

#print axioms weighted_kin_pair
#print axioms weighted_kin
#print axioms weighted_metric
end ADM.Quantum.Motion.Moving
