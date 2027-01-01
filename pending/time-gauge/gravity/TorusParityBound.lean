import TorusParityMixed

/-! # The error in the measured sine is controlled by overlap and two launch residuals -/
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

open TorusRead (balanced)
def ideal (ν v : ℝ) := (1 + Real.sin (ν*v))/2

theorem error {k : Site} {U : Operator} (hu : ∀ x, ‖U x‖ = ‖x‖)
    {x : ↥neutral} (hx : ‖x‖ = 1) {κ L K v δ : ℝ}
    (h0 : ‖⟪x,parity k x⟫_ℂ‖ ≤ δ)
    (h1 : ‖U x - phasor κ L v • x‖ ≤ δ)
    (h2 : ‖U (parity k x) - phasor κ K v • parity k x‖ ≤ δ) :
    |chance k (U (launch k x)) - ideal (κ*(K-L)) v| ≤ 3*δ := by
  have hq := ((parity k).norm_map x).trans hx
  have a := (hu x).trans hx
  have b := (hu (parity k x)).trans hq
  have c : ‖phasor κ L v • x‖ = 1 := by rw [norm_smul,phasor_norm,hx,one_mul]
  have d : ‖phasor κ K v • parity k x‖ = 1 := by rw [norm_smul,phasor_norm,hq,one_mul]
  have hA := (Complex.abs_re_le_norm _).trans (inner_close k a c h1 h1)
  have hB := (Complex.abs_re_le_norm _).trans (inner_close k b d h2 h2)
  have hC := (Complex.abs_im_le_norm _).trans (inner_close k a d h1 h2)
  rw [Complex.sub_re,self_phase k _ (phasor_norm _ _ _)] at hA
  rw [Complex.sub_re,self_phase k _ (phasor_norm _ _ _),(parity k).inner_map_map] at hB
  rw [Complex.sub_im,cross_phase k hx] at hC
  have hD := (Complex.abs_re_le_norm _).trans h0
  have he : U (launch k x) = balanced (U x) (U (parity k x)) Complex.I := by
    rw [launch,balanced,balanced,map_smul,map_add,map_smul]
  have hm := (hu (launch k x)).trans ((launch_norm k x).trans hx)
  rw [he] at hm
  rw [he,expression k _ _ hm,ideal]
  rw [abs_le] at hA hB hC hD ⊢
  constructor <;> linarith

#print axioms error

end ADM.Quantum.TorusAtlas.Clip.WaveParity
