import TorusDefectDynamics

/-! # Sums and products of sector preserving measurements -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Defect
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace
open AntiWick (turn character Invariant)
open AntiWick.Infinite (AllMode AllOcc neutral component physical)
open AntiWick.Infinite.Packet (Localized drift)
open AntiWick.Infinite.Packet.Charge (occupationLaw omitted outside)
open TorusUnitary (Path)
variable {s c a : ℝ} {u : Atlas s c} {b : ScaleTT.Frame} {ρ : TorusQuantum.Width}

open AntiWick.Infinite (End)

variable {j : I} {A B : ℝ → End}

theorem Regular.mul (ha : Regular j A) (hb : Regular j B) :
    Regular j (fun h => A h * B h) := by
  obtain ⟨C,hC⟩ := ha.bounded
  obtain ⟨D,hD⟩ := hb.bounded
  refine ⟨⟨C*D, ?_⟩,fun θ => ?_⟩
  · filter_upwards [hC,hD] with h hc hd
    exact (norm_mul_le (A h) (B h)).trans (mul_le_mul hc hd (norm_nonneg (B h)) ((norm_nonneg (A h)).trans hc))
  have ht := ((ha.small θ).mul_const D).add ((hb.small θ).const_mul C)
  rw [zero_mul,mul_zero,add_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg (_ : End)) ?_ ht
  filter_upwards [small_h.eventually hC,small_h.eventually hD] with p hc hd
  have he (P X Y : End) : P * (X*Y) - (X*Y)*P =
      (P*X-X*P)*Y + X*(P*Y-Y*P) := by
    simp only [sub_mul,mul_sub,mul_assoc]
    abel
  unfold deviation
  rw [he]
  exact (norm_add_le (_ : End) (_ : End)).trans (add_le_add
    ((norm_mul_le (_ : End) (_ : End)).trans (mul_le_mul_of_nonneg_left hd (norm_nonneg (_ : End))))
    ((norm_mul_le (_ : End) (_ : End)).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg (_ : End)))))

theorem Regular.add (ha : Regular j A) (hb : Regular j B) :
    Regular j (fun h => A h + B h) := by
  obtain ⟨C,hC⟩ := ha.bounded
  obtain ⟨D,hD⟩ := hb.bounded
  refine ⟨⟨C+D, ?_⟩,fun θ => ?_⟩
  · filter_upwards [hC,hD] with h hc hd
    exact (norm_add_le (A h) (B h)).trans (add_le_add hc hd)
  have ht := (ha.small θ).add (hb.small θ)
  rw [add_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg (_ : End))
    (Eventually.of_forall fun p => ?_) ht
  have he (P X Y : End) : P * (X+Y) - (X+Y)*P =
      (P*X-X*P) + (P*Y-Y*P) := by
    rw [mul_add,add_mul]
    abel
  unfold deviation
  rw [he]
  exact norm_add_le (_ : End) (_ : End)

#print axioms Regular.mul
#print axioms Regular.add

end ADM.Quantum.TorusAtlas.Clip.Defect
