import DustFading
import Untold

/-!
# Calibration from binary transition probabilities

The existing geometric theorem for finite-rank questions applies
to the orbit of each nonzero vector. Its auxiliary invariant functional
is set to zero. Physical histories here are the strong solutions in
DustDynamics, with initial data in the entire Hilbert space.
-/
noncomputable section
namespace DustEnergy.Band
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
open MeasureTheory Filter Relational Typical
open scoped Topology InnerProductSpace

variable (B : Band)

def motion (t : ℝ) : B.Space →ₗᵢ[ℂ] B.Space :=
  { (B.evolve t).toLinearMap with norm_map' := B.evolve_norm t }

private abbrev embed : B.Space →ₗᵢ[ℂ] B.Space := LinearIsometry.id

private theorem geometry : World B.motion B.embed (fun t => B.evolve t)
    B.energy.toLinearMap 0 where
  none f := by change B.evolve 0 f = f; rw [B.evolve_zero]; rfl
  add s t f := by
    change B.evolve (s+t) f = B.evolve s (B.evolve t f)
    rw [B.evolve_add, ContinuousLinearMap.mul_apply]
  cont := B.strongly_continuous
  energy f := by
    have d := B.schrodinger 0 f
    rw [B.evolve_zero, ContinuousLinearMap.one_apply] at d
    exact d
  stays _ _ := rfl
  still _ _ := rfl

private theorem leaves (h : B.Decays) : Untold.Leaves B.motion B.embed := by
  intro f g
  rw [comap_abs_atTop, ← cocompact_eq_atBot_atTop]
  exact h f g

private theorem projection_orbit (f : B.Space) (s : ℝ) :
    project (B.evolve s f) = Untold.asked B.motion B.embed (fun _ : Fin 1 => f) s := by
  let c : Fin 1 → B.Space := fun _ => f
  have r : LinearMap.range (Typical.put B.embed c).toLinearMap = Submodule.span ℂ {f} := by
    have k : LinearMap.range (Typical.put B.embed c).toLinearMap = Yes c := by
      ext x
      exact ⟨fun ⟨y,h⟩ => (show y.val = x from h) ▸ y.property, fun h => ⟨⟨x,h⟩,rfl⟩⟩
    rw [k]
    simp only [Yes, c, Set.range_const]
  apply ContinuousLinearMap.ext
  intro x
  change project (B.evolve s f) x =
    B.evolve s ((LinearMap.range (Typical.put B.embed c).toLinearMap).starProjection (B.evolve (-s) x))
  simp only [r]
  rw [project_at, B.evolve_norm, B.evolve_turn, Submodule.starProjection_singleton, map_smul]
  rfl

def gap (f : B.Space) (s t : ℝ) :=
  Real.sqrt (1 - B.probability (B.evolve t f) (B.evolve s f))

theorem measured_gap {f : B.Space} (hf : f ≠ 0) (s t : ℝ) :
    B.gap f s t = ‖project (B.evolve s f) - project (B.evolve t f)‖ := by
  rw [gap, probability, project_born, transition (B.evolve_ne_zero hf s) (B.evolve_ne_zero hf t)]

/-- For a full orbit of preparations endowed with binary transition
    probabilities, the group parameter satisfies Pace's local and global
    conditions. Any other such assignment differs by an affine map. -/
theorem relative_time (h : B.Decays) {f : B.Space} (hf : f ≠ 0)
    {R : Type*} (t : R → ℝ) (bij : Function.Bijective t) :
    (∃ k, Pace.Fits (fun a b => B.gap f (t a) (t b)) k t) ∧
    ∀ k (u : R → ℝ), Pace.Fits (fun a b => B.gap f (t a) (t b)) k u →
      ∃ c d : ℝ, d ≠ 0 ∧ ∀ r, u r = c + d * t r := by
  simp only [B.measured_gap hf]
  exact Untold.untold B.geometry (Untold.far B.geometry (B.leaves h)
    (c := fun _ : Fin 1 => f) ⟨0,hf⟩) bij (Q := fun r => project (B.evolve (t r) f))
    (fun r => B.projection_orbit f _)

#print axioms measured_gap
#print axioms relative_time
end DustEnergy.Band
