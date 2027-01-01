import TorusParityRisk

/-! # Resolving the parity interference into three ordinary amplitudes -/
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
variable {x y x' y' : ↥neutral} {δ : ℝ}

theorem expression (k : Site) (x y : ↥neutral) (h : ‖balanced x y Complex.I‖ = 1) :
    chance k (balanced x y Complex.I) =
      (1 + ((⟪x,parity k x⟫_ℂ).re + (⟪y,parity k y⟫_ℂ).re)/2 -
        (⟪x,parity k y⟫_ℂ).im)/2 := by
  have he : parity k (balanced x y Complex.I) = balanced (parity k x) (parity k y) Complex.I :=
    by rw [balanced,balanced,map_smul,map_add,map_smul]
  have hm : ⟪y,parity k x⟫_ℂ = conj ⟪x,parity k y⟫_ℂ := by
    rw [inner_conj_symm,symmetric]
  rw [chance_formula,h,he,conjugate_pair,hm,div_eq_mul_inv (_ + Complex.I * _),
    Complex.mul_re,Complex.add_re,Complex.add_re,Complex.I_mul_re,Complex.sub_im,
    Complex.conj_im]
  norm_num
  ring

theorem inner_close (k : Site) (hx : ‖x‖ = 1) (hy : ‖y'‖ = 1)
    (hd : ‖x-x'‖ ≤ δ) (he : ‖y-y'‖ ≤ δ) :
    ‖⟪x,parity k y⟫_ℂ - ⟪x',parity k y'⟫_ℂ‖ ≤ 2*δ := by
  have h : ⟪x,parity k y⟫_ℂ - ⟪x',parity k y'⟫_ℂ =
      ⟪x,parity k (y-y')⟫_ℂ + ⟪x-x',parity k y'⟫_ℂ := by
    rw [map_sub,inner_sub_left,inner_sub_right]
    abel
  rw [h,two_mul]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)).trans
  rw [(parity k).norm_map,(parity k).norm_map,hx,hy,one_mul,mul_one]
  exact add_le_add he hd

#print axioms expression
#print axioms inner_close

end ADM.Quantum.TorusAtlas.Clip.WaveParity
