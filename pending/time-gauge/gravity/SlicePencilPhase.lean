import SlicePhaseBase
import SliceTilt

/-! # Phase control uniform in singular coefficients -/
noncomputable section
namespace ADM.Slice
open Filter Pair GroupLaw
open scoped Topology
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1200000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {A B C W Y Z : Op E}

namespace Pencil

theorem kick_sum (hk : Commute W Y) (a : ℝ) :
    kick a (W + Y) = kick a W * kick a Y := by
  simp only [kick,smul_add]
  exact NormedSpace.exp_add_of_commute ((hk.smul_left _).smul_right _)

omit [CompleteSpace E] in
theorem kick_scale (a b : ℝ) (W : Op E) : kick a (b • W) = kick (a*b) W := by
  rw [kick_phase,kick_phase,smul_comm Complex.I b,smul_smul]

omit [CompleteSpace E] in
theorem product_bound (A : Op E) (hw : ‖W‖ ≤ 1) (hy : ‖Y‖ ≤ 1) :
    ‖A*(W*Y) - W*Y*A‖ ≤ ‖A*W-W*A‖ + ‖A*Y-Y*A‖ := by
  have he : A*(W*Y) - W*Y*A = (A*W-W*A)*Y + W*(A*Y-Y*A) := by
    simp only [mul_sub,sub_mul,mul_assoc]
    abel
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hy)
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hw)

theorem kick_near (A : Op E) (hw : IsSelfAdjoint W) (hb : Commute B W) (a : ℝ) :
    ‖A * kick a W - kick a W * A‖ ≤ 2 * ‖A-B‖ := by
  have h := kick_intertwine a hb.eq
  have he : A * kick a W - kick a W * A =
      (A-B)*kick a W - kick a W*(A-B) := by
    rw [sub_mul,mul_sub,h]
    abel
  rw [he,two_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (kick_bound hw _))
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (kick_bound hw _))

/-- No coefficient occurs in the estimate. The W and Y probes can use
different nearby couplings, while Z commutes with the test operator itself. -/
theorem three_bound (hw : IsSelfAdjoint W) (hy : IsSelfAdjoint Y) (hz : IsSelfAdjoint Z)
    (hwy : Commute W Y) (hwz : Commute W Z) (hyz : Commute Y Z)
    (hb : Commute B W) (hc : Commute C Y) (ha : Commute A Z) (r a b c : ℝ) :
    let K := kick r (a • W + b • Y + c • Z)
    ‖A*K - K*A‖ ≤ 2*‖A-B‖ + 2*‖A-C‖ := by
  dsimp only
  have h1 := (hwy.smul_left a).smul_right b
  have h2 := ((hwz.smul_left a).add_left (hyz.smul_left b)).smul_right c
  rw [kick_sum h2,kick_sum h1,kick_scale,kick_scale,kick_scale]
  have hw' := kick_bound hw (r*a)
  have hy' := kick_bound hy (r*b)
  have hk : ‖kick (r*a) W * kick (r*b) Y‖ ≤ 1 := (norm_mul_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hy').trans hw')
  refine (product_bound A hk (kick_bound hz _)).trans ?_
  rw [kick_intertwine (r*c) ha.eq,sub_self,norm_zero,add_zero]
  exact (product_bound A hw' hy').trans
    (add_le_add (kick_near A hw hb _) (kick_near A hy hc _))

end Pencil

#print axioms Pencil.kick_sum
#print axioms Pencil.kick_near
#print axioms Pencil.three_bound

end ADM.Slice
