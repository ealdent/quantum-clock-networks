import TorusSharpLaunchPacket
import TorusSharpPhysical

/-! # Physically scaled sharp errors on exact and rounded packet centers -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open Filter MeasureTheory
open scoped Topology Real InnerProductSpace ComplexConjugate
open AntiWick.Infinite (AllMode AllOcc Space neutral ket law matrix coeff momentum analyze)
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000

open LatticeCharge (Site)
open TorusQuantum (Mode)
open Osgood (shearX shearP shearX_canonical shearP_canonical)
open AntiWick.Infinite.Packet
variable {S : Finset Site} {i : Fin 5} {z : ℂ} {x : ↥neutral} {h : ℝ}

theorem momentum_rms_scale (ρ : TorusQuantum.Width) (hh : 0 < h) :
    h / positionScale ρ h = Real.sqrt h * ρ.val / Real.sqrt 2 := by
  have hρ := ρ.property
  have hh' := Real.sqrt_pos.mpr hh
  unfold positionScale
  field_simp
  nlinarith [Real.sq_sqrt hh.le]

theorem EigenSlot.scaled_rms (he : EigenSlot i z x) (hx : ‖x‖ = 1)
    (ρ : TorusQuantum.Width) (hh : 0 < h) :
    ∃ q p : ↥neutral, (x,q) ∈ graph (Q i) ∧ (x,p) ∈ graph (P h i) ∧
      ‖(positionScale ρ h : ℂ) • q -
        (shearX ρ (Real.sqrt h • z) : ℂ) • x‖ = positionScale ρ h / 2 ∧
      ‖(positionScale ρ h : ℂ)⁻¹ • p -
        (shearP ρ (Real.sqrt h • z) : ℂ) • x‖ = h / positionScale ρ h := by
  obtain ⟨q,p,hq,hp,hx',hp'⟩ := he.rms hx h
  have hs := scale_pos ρ hh
  have sx : shearX ρ (Real.sqrt h • z) = positionScale ρ h * z.re := by
    simp only [shearX,ContinuousLinearMap.smul_apply,smul_eq_mul,Complex.reCLM_apply,
      Complex.smul_re,positionScale]
    ring
  have sp : shearP ρ (Real.sqrt h • z) = (positionScale ρ h)⁻¹ * (2*h*z.im) := by
    simp only [shearP,ContinuousLinearMap.smul_apply,smul_eq_mul,Complex.imCLM_apply,
      Complex.smul_im]
    rw [show (positionScale ρ h)⁻¹ * (2*h*z.im) = 2 * (h / positionScale ρ h) * z.im
      by ring,momentum_rms_scale ρ hh]
    field_simp
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  refine ⟨q,p,hq,hp,?_,?_⟩
  · rw [sx,Complex.ofReal_mul,mul_smul,← smul_sub,norm_smul,hx',Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hs]
    ring
  · rw [sp,Complex.ofReal_mul,Complex.ofReal_inv,mul_smul,← smul_sub,norm_smul,hp',
      norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs,abs_of_pos hh]
    ring

/-- The finite center may depend on h. Here the errors are measured about
that very center, before any limit of the approximating labels. -/
theorem finite_rms {t : Mode S → ℂ} (ht : AntiWick.Infinite.Packet.Admissible t) (ρ : TorusQuantum.Width)
    (hh : 0 < h) (i : Fin 5) :
    ∃ q p : ↥neutral, (state t h,q) ∈ graph (Q i) ∧ (state t h,p) ∈ graph (P h i) ∧
      ‖(positionScale ρ h : ℂ) • q - (shearX ρ (t (.inl i)) : ℂ) • state t h‖ =
        positionScale ρ h / 2 ∧
      ‖(positionScale ρ h : ℂ)⁻¹ • p - (shearP ρ (t (.inl i)) : ℂ) • state t h‖ =
        h / positionScale ρ h := by
  have e := (finite_eigen t h i).scaled_rms (state_unit ht hh) ρ hh
  simpa only [AntiWick.Infinite.Packet.center,Pi.smul_apply,
    smul_inv_smul₀ (Real.sqrt_pos.mpr hh).ne'] using e

theorem fixed_rms {α : Labels} (ha : SquareSummable α) (ρ : TorusQuantum.Width)
    (hh : 0 < h) (i : Fin 5) :
    let ψ := Fixed.packet α ha h
    ∃ q p : ↥neutral, (ψ,q) ∈ graph (Q i) ∧ (ψ,p) ∈ graph (P h i) ∧
      ‖(positionScale ρ h : ℂ) • q - (shearX ρ (α (mode i)) : ℂ) • ψ‖ =
        positionScale ρ h / 2 ∧
      ‖(positionScale ρ h : ℂ)⁻¹ • p - (shearP ρ (α (mode i)) : ℂ) • ψ‖ =
        h / positionScale ρ h := by
  have e := (fixed_eigen α ha h i).scaled_rms (Fixed.packet_unit ha h) ρ hh
  simpa only [Fixed.label,Pi.smul_apply,smul_inv_smul₀ (Real.sqrt_pos.mpr hh).ne'] using e

theorem chart_rms (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (q₀ p₀ : TorusAtlas.Coord)
    (ha : SquareSummable (Chart.canonical β ρ q₀ p₀)) (hh : 0 < h) (i : Fin 5) :
    let ψ := Fixed.packet _ ha h
    ∃ q p : ↥neutral, (ψ,q) ∈ graph (Q i) ∧ (ψ,p) ∈ graph (P h i) ∧
      ‖(positionScale ρ h : ℂ) • q - (q₀.1 i : ℂ) • ψ‖ = positionScale ρ h / 2 ∧
      ‖(positionScale ρ h : ℂ)⁻¹ • p - (p₀.1 i : ℂ) • ψ‖ = h / positionScale ρ h := by
  simpa only [mode,shearX_canonical,shearP_canonical] using fixed_rms ha ρ hh i

#print axioms momentum_rms_scale
#print axioms EigenSlot.scaled_rms
#print axioms finite_rms
#print axioms fixed_rms
#print axioms chart_rms
end ADM.Quantum.Sharp.Free
