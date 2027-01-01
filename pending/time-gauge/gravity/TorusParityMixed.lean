import TorusParityInterference

/-! # The parity cross term has the signed relative phase -/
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

theorem cancel_phase {w : ℂ} (hw : ‖w‖ = 1) : conj w * w = 1 := by
  rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hw,one_pow,Complex.ofReal_one]

theorem self_phase (k : Site) (x : ↥neutral) {w : ℂ} (hw : ‖w‖ = 1) :
    ⟪w • x,parity k (w • x)⟫_ℂ = ⟪x,parity k x⟫_ℂ := by
  rw [map_smul,inner_smul_left,inner_smul_right,← mul_assoc,cancel_phase hw,one_mul]

theorem cross_phase (k : Site) {x : ↥neutral} (hx : ‖x‖ = 1) (κ L K v : ℝ) :
    (⟪phasor κ L v • x,parity k (phasor κ K v • parity k x)⟫_ℂ).im =
      -Real.sin (κ*(K-L)*v) := by
  have he : phasor κ (K-L) v = Complex.exp (((-(κ*(K-L)*v) : ℝ):ℂ)*Complex.I) := by
    unfold phasor; congr 1; push_cast; ring
  rw [map_smul,twice,inner_smul_left,inner_smul_right,inner_self_eq_norm_sq_to_K,hx,
    RCLike.ofReal_one,one_pow,mul_one,← phasor_add κ L K v,← mul_assoc,
    cancel_phase (phasor_norm _ _ _),one_mul,he,Complex.exp_ofReal_mul_I_im,Real.sin_neg]

#print axioms self_phase
#print axioms cross_phase

end ADM.Quantum.TorusAtlas.Clip.WaveParity
