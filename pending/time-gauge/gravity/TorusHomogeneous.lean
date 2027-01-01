import TorusHomogeneousFinite
import TorusHomogeneousPhysical
import TorusHomogeneousRelabel
import TorusHomogeneousSpacetime

/-! # Nonstationary local vacuum spacetimes with a geometric shear clock

The construction starts at the isotropic spatial metric with a small nonzero
momentum in any one of the five independent homogeneous shear directions.
-/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Homogeneous
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site idx)
open TensorForm (Index)
open LatticeLift LatticeReduced
open LatticeAtlas (Free Sequence coefficient site)
open TorusModuli (Hom Input)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000
variable {s c : ℝ} {u : Atlas s c} {d : State}

open TorusMetric
variable {ε p : ℝ} {γ : ℝ → State} {j : Fin 5}

/-- The same smooth path solves the equations at all cutoffs, and in the full
metric and momentum variables. It starts at scale s and measures elapsed
log scale relative to that point. -/
theorem Clock.spacetime (h : Clock u j p ε γ) :
    ContDiffOn ℝ ∞ γ (Ioo (-ε) ε) ∧
    StrictMonoOn (signal u γ j) (Ioo (-ε) ε) ∧
    (∀ b : Gauge u, StrictMonoOn (proper b γ) (Ioo (-ε) ε)) ∧
    ∀ t ∈ Ioo (-ε) ε, (γ t).1 = s+t ∧
      (∀ b : Gauge u, ADMAt b γ t) ∧
      ∀ S : Finset Site, HasDerivAt (fun y => project S (γ y)) (u.flow S (project S (γ t))) t := by
  refine ⟨h.smooth,h.strict,h.proper_strict,?_⟩
  intro t ht
  exact ⟨by rw [h.time ht,datum_eq],fun b => h.adm b ht,fun S => h.finite S ht⟩

/-- No atlas, gauge, time interval, initial kick or solution needs to be
provided. Every nonzero branch and every strictly positive tolerance work. -/
theorem nonstationary (s : ℝ) {c : ℝ} (hc : c ≠ 0) (j : Fin 5) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (u : Atlas s c) (b : Gauge u) (p ε : ℝ) (γ : ℝ → State),
      p ≠ 0 ∧ |p| < δ ∧ 0 < ε ∧ Clock u j p ε γ ∧
      ContDiffOn ℝ ∞ γ (Ioo (-ε) ε) ∧
      StrictMonoOn (signal u γ j) (Ioo (-ε) ε) ∧
      StrictMonoOn (proper b γ) (Ioo (-ε) ε) ∧
      ∀ t ∈ Ioo (-ε) ε, (γ t).1 = s+t ∧ ADMAt b γ t ∧
        ∀ S : Finset Site, HasDerivAt (fun y => project S (γ y)) (u.flow S (project S (γ t))) t := by
  obtain ⟨u⟩ := atlas_exists s hc
  obtain ⟨b⟩ := gauge_exists u
  obtain ⟨p,ε,γ,hp,hp',h⟩ := clock_exists u j hδ
  obtain ⟨hs,hm,ht,ha⟩ := h.spacetime
  exact ⟨u,b,p,ε,γ,hp,hp',h.pos,h,hs,hm,ht b,fun t hy =>
    ⟨(ha t hy).1,(ha t hy).2.1 b,(ha t hy).2.2⟩⟩

#print axioms Clock.spacetime
#print axioms nonstationary
#print axioms Trajectory.unique_pure
#print axioms Trajectory.finite_unique
#print axioms ADMAt.physical_balance
#print axioms Clock.no_relabel
#print axioms Clock.proper_bounds
#print axioms Trajectory.proper_line
end ADM.Quantum.TorusAtlas.Homogeneous
