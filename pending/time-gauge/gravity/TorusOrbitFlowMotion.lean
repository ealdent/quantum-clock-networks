import TorusOrbitFlowWaveEnergy

/-! # The actual continuum canonical rates, coefficient by coefficient -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology Uniformity InnerProductSpace ComplexConjugate
open AntiWick (Fock Invariant turn)
open AntiWick.Infinite (AllMode neutral component End)
open AntiWick.Infinite.Packet (Labels Localized Initialized)
open TorusAtlas (Atlas Ball Coord)
open TorusAtlas.Clip (Window)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
variable {F G U : ℝ → Detector} {T D C a s c : ℝ}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {u : Atlas s c}
  {w : Window u a} {α : ℝ → Labels} {ψ : ℝ → ↥neutral}

open AntiWick.Infinite
open LatticeCharge (Site)
open TorusQuantum (Mode)
open TorusAtlas.Clip (time time_mem rawQ_cont rawP_cont check_cont)
variable {R : Finset Site} {B : Detector} {H : Probe (Mode R)} {frame : ScaleTT.Frame}

open TorusAtlas (State shearUnit)
open TorusAtlas.Clip (single single_le identity_on ProfileReduction)
open scoped ContDiff
variable {x p : ℝ → Coord} {g : Fin 5} {t r : ℝ}

open TorusAtlas (wave tone tone_apply)
open LatticeCharge (idx)
open LatticeAtlas (envelope envelope_pos)
open TorusAtlas.Clip (slots unchanged bound slots_injective encode qr)
open AntiWick.Infinite.Packet.Chart (canonical canonical_eq)
variable {d : TorusAtlas.State}


/-- Same circular conventions as the physical labels. This is a pointwise
field of coefficients. No weighted norm summability of the rates is required. -/
def motion (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (u : Atlas s c)
    (d : TorusAtlas.State) : Labels
  | .inl g => ⟨ρ.val * u.velocity d (shearUnit g) / Real.sqrt 2,
      u.force d (shearUnit g) / (Real.sqrt 2 * ρ.val)⟩
  | .inr (i,b) =>
    ⟨(β.width i * u.velocity d (wave i 0) -
      chirality b * u.force d (wave i 1) / β.width i) / 2,
     (u.force d (wave i 0) / β.width i +
      chirality b * β.width i * u.velocity d (wave i 1)) / 2⟩

private theorem normalize_two (A : ℝ) :
    A / Real.sqrt 2 / Real.sqrt 2 = A / 2 := by
  rw [div_eq_mul_inv,div_eq_mul_inv,mul_assoc,← mul_inv,Real.mul_self_sqrt (by norm_num),
    div_eq_mul_inv]

theorem ChartTrack.motion_re (q : ChartTrack T β ρ w F x p) (ht : |t| ≤ T)
    (j : AllMode) :
    (motion β ρ u (s+t,x t,p t) j).re =
       quadrature 1 (clockK (unitFrame β) ρ w t).toProbe j Complex.I
         (labels β ρ x p t) / Real.sqrt 2 := by
  rcases j with g|⟨i,b⟩
  · rw [shear_energy_P q ht]
    rfl
  rw [wave_energy q ht,wave_split,normalize_two]
  simp only [motion,Complex.I_re,Complex.I_im]
  ring

theorem ChartTrack.motion_im (q : ChartTrack T β ρ w F x p) (ht : |t| ≤ T)
    (j : AllMode) :
    (motion β ρ u (s+t,x t,p t) j).im =
       -(quadrature 1 (clockK (unitFrame β) ρ w t).toProbe j 1
         (labels β ρ x p t) / Real.sqrt 2) := by
  rcases j with g|⟨i,b⟩
  · rw [shear_energy_Q q ht]
    simp only [motion]
    ring
  rw [wave_energy q ht,wave_split,normalize_two]
  simp only [motion,Complex.one_re,Complex.one_im]
  ring

#print axioms ChartTrack.motion_re
#print axioms ChartTrack.motion_im
end ADM.Quantum.Osgood
