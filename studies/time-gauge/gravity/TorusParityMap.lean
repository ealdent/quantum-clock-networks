import TorusParitySign

/-! # The local parity is a self-adjoint isometry on the exact physical space -/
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

open AntiWick.Infinite (Space)

def parityOn (k : Site) (x : AntiWick.Infinite.Space) : AntiWick.Infinite.Space :=
  ⟨fun μ => sign k μ * x μ,by
    apply memℓp_gen
    simpa only [norm_mul,sign_unit,one_mul] using
      ((memℓp_gen_iff (p:=2) (by norm_num)).mp (lp.memℓp x))⟩

theorem parity_norm (k : Site) (x : AntiWick.Infinite.Space) : ‖parityOn k x‖ = ‖x‖ := by
  rw [lp.norm_eq_tsum_rpow (by norm_num) (parityOn k x),lp.norm_eq_tsum_rpow (by norm_num) x]
  have he (μ : AllOcc) : ‖parityOn k x μ‖ = ‖x μ‖ := by
    change ‖sign k μ * x μ‖ = _
    rw [norm_mul,sign_unit,one_mul]
  simp only [he]

def parity (k : Site) : ↥neutral →ₗᵢ[ℂ] ↥neutral where
  toFun x := ⟨parityOn k x.val,fun μ hμ => by
    change sign k μ * x.val μ = 0
    rw [x.property μ hμ,mul_zero]⟩
  map_add' x y := by
    apply Subtype.ext
    apply lp.ext
    funext μ
    exact mul_add (sign k μ) (x.val μ) (y.val μ)
  map_smul' r x := by
    apply Subtype.ext
    apply lp.ext
    funext μ
    exact mul_left_comm (sign k μ) r (x.val μ)
  norm_map' x := parity_norm k x.val

theorem entry (k : Site) (x : ↥neutral) (μ : AllOcc) :
    (parity k x).val μ = sign k μ * x.val μ := rfl

theorem twice (k : Site) (x : ↥neutral) : parity k (parity k x) = x := by
  apply Subtype.ext
  apply lp.ext
  funext μ
  rw [entry,entry,← mul_assoc,sign_cancel,one_mul]

theorem symmetric (k : Site) (x y : ↥neutral) :
    ⟪parity k x,y⟫_ℂ = ⟪x,parity k y⟫_ℂ := by
  conv_lhs => rhs; rw [← twice k y]
  exact (parity k).inner_map_map x (parity k y)

#print axioms parity_norm
#print axioms twice
#print axioms symmetric

end ADM.Quantum.TorusAtlas.Clip.WaveParity
