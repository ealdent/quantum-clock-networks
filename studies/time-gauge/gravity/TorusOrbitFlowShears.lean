import TorusOrbitFlowShearEnergy

/-! # The actual Hamilton equations for the homogeneous shears -/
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


private theorem normalizeX (ρ : TorusQuantum.Width) (v f : ℝ) :
    shearX ρ 1 / Real.sqrt 2 * (ρ.val * v) -
      shearX ρ Complex.I / Real.sqrt 2 * (-f/ρ.val) = v := by
  have h₂ : 0 < Real.sqrt 2 := by positivity
  have hρ := ρ.property
  simp [shearX]
  field_simp

private theorem normalizeP (ρ : TorusQuantum.Width) (v f : ℝ) :
    shearP ρ 1 / Real.sqrt 2 * (ρ.val * v) -
      shearP ρ Complex.I / Real.sqrt 2 * (-f/ρ.val) = f := by
  have h₂ : 0 < Real.sqrt 2 := by positivity
  have hρ := ρ.property
  simp [shearP]
  field_simp

theorem ChartTrack.shears (q : ChartTrack T β ρ w F x p)
    (e : Comparison T D C β ρ w F G)
    (hv : LatticeExact.Vacuum c (u.z (s,x 0,p 0)) (u.W (s,x 0,p 0)))
    (ht : |t| < T) (g : Fin 5) :
    HasDerivAt (fun r => (x r).1 g) (u.velocity (s+t,x t,p t) (shearUnit g)) t ∧
    HasDerivAt (fun r => (p r).1 g) (u.force (s+t,x t,p t) (shearUnit g)) t := by
  obtain ⟨_,hψ⟩ := Packet.Chart.prepare β ρ u q.center hv
  have h₁ := e.shear_rate (q.track e) hψ.localized g (shearX ρ) ht
  have h₂ := e.shear_rate (q.track e) hψ.localized g (shearP ρ) ht
  rw [shear_energy_P q ht.le, shear_energy_Q q ht.le, normalizeX] at h₁
  rw [shear_energy_P q ht.le, shear_energy_Q q ht.le, normalizeP] at h₂
  simp only [labels,shearX_canonical,shearP_canonical] at h₁ h₂
  exact ⟨h₁,h₂⟩

#print axioms ChartTrack.shears
end ADM.Quantum.Osgood
