import TorusParitySlope

/-! # Controlling the parity current as the state and generator change -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.WaveParity
open Filter Set
open LatticeCharge (Site idx)
open TorusUnitary (Path)
open AntiWick.Infinite (AllMode AllOcc neutral physical component vacuum vacuum_unit)
open AntiWick (Invariant)
open AntiWick.Infinite.Packet (Localized scaled observable)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open InsideWave Short WaveRead AntiWick.Infinite.Packet
variable {s c a d : ℝ} {u : Atlas s c} {i j k : Site} {b : ScaleTT.Frame} {ρ : TorusQuantum.Width}

variable {x y : ↥neutral} {M : ℝ}

theorem velocity_state (k : Site) (B : Operator) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    |velocity k B y - velocity k B x| ≤ 2 * ‖B‖ * ‖y-x‖ := by
  rw [velocity,velocity,← Complex.sub_im]
  refine (Complex.abs_im_le_norm _).trans ?_
  have h : ⟪parity k y,B y⟫_ℂ - ⟪parity k x,B x⟫_ℂ =
      ⟪parity k (y-x),B y⟫_ℂ + ⟪parity k x,B (y-x)⟫_ℂ := by
    rw [map_sub,map_sub,inner_sub_left,inner_sub_right]
    abel
  rw [h]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)).trans
  rw [(parity k).norm_map,(parity k).norm_map,hx,one_mul]
  have he := mul_le_mul_of_nonneg_left (B.le_opNorm y) (norm_nonneg (y-x))
  rw [hy,mul_one] at he
  exact (add_le_add he (B.le_opNorm (y-x))).trans_eq (by ring)

theorem velocity_energy (k : Site) (B T : Operator) (hx : ‖x‖ = 1) :
    |velocity k B x - velocity k T x| ≤ ‖B-T‖ := by
  rw [velocity,velocity,← Complex.sub_im,← inner_sub_right,← ContinuousLinearMap.sub_apply]
  refine (Complex.abs_im_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  rw [(parity k).norm_map,hx,one_mul]
  simpa only [hx,mul_one] using (B-T).le_opNorm x

#print axioms velocity_state
#print axioms velocity_energy

end ADM.Quantum.TorusAtlas.Clip.WaveParity
