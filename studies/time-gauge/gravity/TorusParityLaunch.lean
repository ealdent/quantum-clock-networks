import TorusParityEffect

/-! # A parity quadrature normalized exactly before the two packet centers separate -/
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

open TorusRead (balanced half_sq)

def launch (k : Site) (x : ↥neutral) := balanced x (parity k x) Complex.I

theorem conjugate_pair (x y z w : ↥neutral) :
    ⟪balanced x y Complex.I,balanced z w Complex.I⟫_ℂ =
    (⟪x,z⟫_ℂ + ⟪y,w⟫_ℂ + Complex.I * (⟪x,w⟫_ℂ - ⟪y,z⟫_ℂ))/2 := by
  have he : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = 1/2 := by
    rw [← Complex.ofReal_pow,half_sq]; norm_num
  rw [balanced,balanced,inner_smul_left,inner_smul_right,Complex.conj_ofReal,← mul_assoc,← sq,he]
  simp only [inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,Complex.conj_I]
  linear_combination -⟪y,w⟫_ℂ/2 * Complex.I_sq

theorem launch_norm (k : Site) (x : ↥neutral) : ‖launch k x‖ = ‖x‖ := by
  have he : ⟪launch k x,launch k x⟫_ℂ = ⟪x,x⟫_ℂ := by
    rw [launch,conjugate_pair,(parity k).inner_map_map,symmetric,sub_self]
    ring
  rw [norm_eq_sqrt_re_inner (𝕜:=ℂ) (launch k x),norm_eq_sqrt_re_inner (𝕜:=ℂ) x,he]

theorem launch_clean (k : Site) {R : Finset AllMode} {h C : ℝ} {x : ↥neutral}
    (hx : Clean R h C x) : Clean R h C (launch k x) :=
  hx.linear (flipped_clean k hx) _ _

theorem rotating (k : Site) (x : ↥neutral) :
    parity k (launch k x) = balanced (parity k x) x Complex.I := by
  rw [launch,balanced,balanced,map_smul,map_add,map_smul,twice]

theorem flux (k : Site) (x : ↥neutral) {B : Operator} (hb : IsSelfAdjoint B) :
    (⟪parity k (launch k x),B (launch k x)⟫_ℂ).im = (offset k B x).re/2 := by
  have hm : B (launch k x) = balanced (B x) (B (parity k x)) Complex.I := by
    rw [launch,balanced,balanced,map_smul,map_add,map_smul]
  have hs : ⟪parity k x,B x⟫_ℂ = conj ⟪x,B (parity k x)⟫_ℂ := by
    rw [inner_conj_symm]
    exact (hb.isSymmetric (parity k x) x).symm
  rw [rotating,hm,conjugate_pair,hs,offset]
  rw [div_eq_mul_inv,Complex.mul_im,Complex.add_im,Complex.add_im,Complex.conj_im,
    Complex.I_mul_im,Complex.sub_re]
  norm_num
  ring

#print axioms conjugate_pair
#print axioms launch_norm
#print axioms launch_clean
#print axioms flux

end ADM.Quantum.TorusAtlas.Clip.WaveParity
