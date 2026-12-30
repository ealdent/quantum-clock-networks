import TorusGravitonOpDynamics

/-! # The paired traveling-wave hierarchy on the physical vacuum clock -/

noncomputable section
namespace ADM.Quantum.Osgood.Pair
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open AntiWick (basis basis_left)
open AntiWick.Infinite (AllMode AllOcc Space vacuum)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open AntiWick.Infinite (vacuum_unit)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
variable {s c a k T : ℝ} {u : Atlas s c} {window : Window u a}
  {i : Site} {β : ℝ → ScaleTT.Frame} {ρ : TorusQuantum.Width}

/-- Matched traveling-mode entries on the actual evolved physical vacuum. -/
def vacuumEntries (i : Site) (β : ℝ → ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (window : Window u a) : Fluct.Family := fun h n m t =>
  unitEntry i (fockPath (β h) ρ window vacuum t) n m

/-- Supply a two-label symbol estimate and its scaled spectator cost.
The exact vacuum propagator supplies the evolution, norm and initial data. -/
theorem vacuumEntries_approx {C : ℝ → ℝ → Probe AllMode}
    (hs : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t, |t| ≤ T →
      (∀ z, 0 ≤ (C h t).value z) ∧
      (∀ z w, (C h t).value (Function.update z (left i) w) = (C h t).value z) ∧
      (∀ z w, (C h t).value (Function.update z (right i) w) = (C h t).value z) ∧
      (∀ z, |(clockK (β h) ρ window t).value z - (clockK (β h) ρ window t).value (erase i z) -
        (β h).hbar * form k t (z (left i)) (z (right i))| ≤
        (1 + ‖z (left i)‖^4 + ‖z (right i)‖^4) * (C h t).value z))
    (he : UniformZero (𝓝[>] (0:ℝ)) T (fun h t =>
      expect (C h t).op (fockPath (β h) ρ window vacuum t) / (β h).hbar)) :
    Approx k T (vacuumEntries i β ρ window) := by
  refine unitEntry_approx (i:=i) (V:=fun h => fockPath (β h) ρ window vacuum)
    (H:=fun h t => (clockK (β h) ρ window t).toProbe) (G:=C)
    (hbar:=fun h => (β h).hbar) ?_ ?_ ?_ he
  · intro h _ t _
    change ‖clockU (β h) ρ window t vacuum‖ ≤ 1
    rw [LinearIsometryEquiv.norm_map,vacuum_unit]
  · intro h _
    simp only [fockPath,clockU,add_zero]
    rw [(TorusAtlas.Clip.continuum (β h) ρ window).evolve_self]
  · filter_upwards [hs] with h hh
    exact ⟨(β h).hbar_pos,fun t ht =>
      ⟨fockPath_deriv (β h) ρ window vacuum_unit.le t,hh t ht⟩⟩

#print axioms vacuumEntries_approx

end ADM.Quantum.Osgood.Pair
