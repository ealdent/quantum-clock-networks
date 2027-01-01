import TorusOrbitFlowShearGerm

/-! # The quadrature derivatives of the true chart Hamiltonian -/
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

theorem shear_energy (q : ChartTrack T β ρ w F x p) (ht : |t| ≤ T)
    (g : Fin 5) (v : ℂ) :
    quadrature 1 (clockK (unitFrame β) ρ w t).toProbe (.inl g) v (labels β ρ x p t) =
      ((-4/c) * fderiv ℝ u.H (s+t,x t,p t) (shearDirection ρ g v)) / Real.sqrt 2 := by
  let y : TorusAtlas.State := (s+t,x t,p t)
  let d := shearDirection ρ g v
  have h : HasDerivAt (fun l : ℝ => y + l • d) d 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const d).const_add y
  have hh : HasFDerivAt u.H (fderiv ℝ u.H y) (y + (0:ℝ) • d) := by
    rw [zero_smul,add_zero]
    exact (u.analytic_H (q.inside ht)).differentiableAt.hasFDerivAt
  apply real_quadrature
  exact ((hh.comp_hasDerivAt (0:ℝ) h).const_mul (-4/c)).congr_of_eventuallyEq
    (shear_energy_germ q ht g v)

theorem shear_energy_Q (q : ChartTrack T β ρ w F x p) (ht : |t| ≤ T)
    (g : Fin 5) :
    quadrature 1 (clockK (unitFrame β) ρ w t).toProbe (.inl g) 1 (labels β ρ x p t)
      = -u.force (s+t,x t,p t) (shearUnit g) / ρ.val := by
  have h : shearDirection ρ g 1 =
      (Real.sqrt 2 / ρ.val) • ((0,shearUnit g,0) : TorusAtlas.State) := by
    simp [shearDirection,shearX,shearP]
  rw [shear_energy q ht,h,map_smul,smul_eq_mul,TorusAtlas.Atlas.force]
  have h₂ : 0 < Real.sqrt 2 := by positivity
  have hρ := ρ.property
  field_simp

theorem shear_energy_P (q : ChartTrack T β ρ w F x p) (ht : |t| ≤ T)
    (g : Fin 5) :
    quadrature 1 (clockK (unitFrame β) ρ w t).toProbe (.inl g) Complex.I (labels β ρ x p t)
      = ρ.val * u.velocity (s+t,x t,p t) (shearUnit g) := by
  have h : shearDirection ρ g Complex.I =
      (Real.sqrt 2 * ρ.val) • ((0,0,shearUnit g) : TorusAtlas.State) := by
    simp [shearDirection,shearX,shearP]
  rw [shear_energy q ht,h,map_smul,smul_eq_mul,TorusAtlas.Atlas.velocity]
  have h₂ : 0 < Real.sqrt 2 := by positivity
  field_simp

#print axioms shear_energy_Q
#print axioms shear_energy_P
end ADM.Quantum.Osgood
