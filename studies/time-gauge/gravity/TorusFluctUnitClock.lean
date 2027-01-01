import TorusFluctUnitDynamics
import TorusFluctUnitPhysical
import TorusFluctODE
import TorusOrbitBoundDynamics

/-! # Applying the matrix-unit estimate to the actual vacuum clock trajectory -/

noncomputable section
namespace ADM.Quantum.Osgood.Fluct
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
open AntiWick (Fock basis basis_left)
open AntiWick.Infinite (AllMode AllOcc Space vacuum)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000

open AntiWick.Infinite (vacuum_unit)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)

variable {s c A gain T : ℝ} {u : Atlas s c}
  {j : Fin 5} {β : ℝ → ScaleTT.Frame} {ρ : TorusQuantum.Width} {window : Window u A}

/-- Even-sector entries for the evolved physical vacuum at a family of frames. -/
def vacuumEntries (j : Fin 5) (β : ℝ → ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (window : Window u A) : Family := fun h n m t =>
  unitEntry (.inl j) (fockPath (β h) ρ window vacuum t) n m

/-- The model-specific inputs are a pointwise Taylor bound and a uniformly
small spectator cost after division by Planck's constant. The evolution,
normalization and initial data come from the existing physical propagator. -/
theorem vacuumEntries_approx {G : ℝ → ℝ → Probe AllMode} {k : ℕ}
    (hs : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t, |t| ≤ T →
      (∀ z, 0 ≤ (G h t).value z) ∧
      (∀ z w, (G h t).value (Function.update z (.inl j) w) = (G h t).value z) ∧
      (∀ z, |(clockK (β h) ρ window t).value z -
        (clockK (β h) ρ window t).value (Function.update z (.inl j) 0) -
        ((β h).hbar * lambda gain t) * (2 * (z (.inl j)).im^2)| ≤
        (1 + ‖z (.inl j)‖^k) * (G h t).value z))
    (he : UniformZero (𝓝[>] (0:ℝ)) T (fun h t =>
      expect (G h t).op (fockPath (β h) ρ window vacuum t) / (β h).hbar)) :
    Approx gain T (vacuumEntries j β ρ window) := by
  refine unitEntry_approx (i:=.inl j) (k:=k) (V:=fun h => fockPath (β h) ρ window vacuum)
    (H:=fun h t => (clockK (β h) ρ window t).toProbe) (G:=G)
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

/-- A fixed bounded self-adjoint physical operator separates all pairs of
times in one interval, uniformly for small positive parameters. -/
theorem shearReadout_separation (h : Approx gain T (vacuumEntries j β ρ window))
    (hg : gain ≠ 0) (hT : 0 < T) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ T ∧ ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ t₁ t₂ : ℝ,
      |t₁| ≤ τ → |t₂| ≤ τ →
      |gain| * b 0 / 2 * |t₂ - t₁| ≤
      |expect (shearReadout j) (clockU (β r) ρ window t₂ vacuum) -
        expect (shearReadout j) (clockU (β r) ρ window t₁ vacuum)| := by
  obtain ⟨τ,hτ,hτ',hs⟩ := h.separation hg hT
  refine ⟨τ,hτ,hτ',?_⟩
  filter_upwards [hs] with r hr t₁ t₂ h₁ h₂
  rw [shearReadout_expect,shearReadout_expect]
  exact hr t₁ t₂ h₁ h₂

#print axioms vacuumEntries_approx
#print axioms shearReadout_separation

end ADM.Quantum.Osgood.Fluct
