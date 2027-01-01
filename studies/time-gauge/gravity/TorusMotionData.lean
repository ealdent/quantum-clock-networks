import TorusMotionPositive
import TorusMotionSourceDiff
import TorusMotionStrong

/-! # Uniform complementary estimates from the chart equations -/
noncomputable section
namespace ADM.Quantum.Motion
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace Wheeler
open LatticeLift (kin)
open TorusAtlas (Atlas Ball Coord frame)
open TorusAtlas.Clip (Window)
open TorusModuli (Hom)
open TorusStaticKin (lap hess correction reduce)
open Real (exp sqrt)
variable {s c a : ℝ} {u : Atlas s c} {d : TorusAtlas.State} {z : Q}
  {f g₀ : R} {X A B : Tensor R} {V : Vec R}
open TorusAtlas.Local (JointAt)
open TorusAtlas (weaken)
open TorusLapse (Cap)
variable {ε : ℝ} {F : Input → R}

theorem strongData (u : Atlas s c) : ∃ K : ℝ, 1 ≤ K ∧ StrongData u K := by
  obtain ⟨A,ha,hA⟩ := positive u
  obtain ⟨B,hb,hB⟩ := source_bounds u
  obtain ⟨C,hc,hC⟩ := source_diff u
  obtain ⟨D,hd,hD⟩ := scalar_lip u
  obtain ⟨E,he,hE⟩ := divergence_diff u
  let K := 1+A+B+C+D+E
  have hk : 1 ≤ K := by unfold K; linarith
  refine ⟨K,hk,⟨?_,?_,fun _ h => scalar_small u h,?_,?_,?_,?_⟩⟩
  · exact hA.mono fun d h => h.mono (by unfold K; linarith)
  · exact hB.mono fun d h => h.1.trans
      (mul_le_mul_of_nonneg_right (by unfold K; linarith) (H2_nonnegative _))
  · exact divergence_small u (zero_lt_one.trans_le hk)
  · filter_upwards [hC] with p h hw
    exact (h hw).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by unfold K; linarith) (norm_nonneg _)) (H2_nonnegative _))
  · filter_upwards [hD] with p h x i j
    exact (h x i j).trans (mul_le_mul_of_nonneg_right (by unfold K; linarith) (norm_nonneg _))
  · filter_upwards [hE] with p h hw
    exact (h hw).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by unfold K; linarith) (norm_nonneg _)) (G_nonneg _))

#print axioms strongData

end ADM.Quantum.Motion
