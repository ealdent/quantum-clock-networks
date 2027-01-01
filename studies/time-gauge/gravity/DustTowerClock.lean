import DustTowerSolutions
import DustTowerDecay
import Untold

/-!
# Reading time from the completed dynamics

The distance between two rank-one projections is obtained from binary
transition probabilities. For a band with decaying amplitudes, even a
state with infinitely many nonzero components determines an affine time
coordinate on its full orbit. The auxiliary functional in World is zero.
-/
noncomputable section
namespace DustEnergy.Towers
open MeasureTheory Filter Relational Typical
open scoped InnerProductSpace Topology
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000

variable {W : Type} [AddCommGroup W] [Module ℂ W] {H : Module.End ℂ W}
variable (T : Towers H) (B : Band)

def motion (t : ℝ) : T.Space B →ₗᵢ[ℂ] T.Space B :=
  { (T.evolve B t).toLinearMap with norm_map' := T.evolve_norm B t }

private theorem geometry :
    World (T.motion B) LinearIsometry.id (fun t => T.evolve B t)
      (T.energy B).toLinearMap 0 where
  none f := by change T.evolve B 0 f = f; rw [T.evolve_zero]; rfl
  add s t f := by
    change T.evolve B (s+t) f = T.evolve B s (T.evolve B t f)
    rw [T.evolve_add, ContinuousLinearMap.mul_apply]
  cont := T.strongly_continuous B
  energy f := by
    have d := T.schrodinger B 0 f
    rw [T.evolve_zero, ContinuousLinearMap.one_apply] at d
    exact d
  stays _ _ := rfl
  still _ _ := rfl

private theorem leaves (h : B.Decays) :
    Untold.Leaves (T.motion B) (LinearIsometry.id : T.Space B →ₗᵢ[ℂ] T.Space B) := by
  intro f g
  rw [comap_abs_atTop, ← cocompact_eq_atBot_atTop]
  exact T.decays B h f g

private theorem one_projection {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {V : ℝ → K →ₗᵢ[ℂ] K} {U : ℝ → K → K} {A : K →ₗ[ℂ] K}
    (w : World V LinearIsometry.id U A 0) (f : K) (s : ℝ) :
    Relational.project (V s f) = Untold.asked V LinearIsometry.id (fun _ : Fin 1 => f) s := by
  let c : Fin 1 → K := fun _ => f
  let j : K →ₗᵢ[ℂ] K := LinearIsometry.id
  have r : LinearMap.range (Typical.put j c).toLinearMap = Submodule.span ℂ {f} := by
    have k : LinearMap.range (Typical.put j c).toLinearMap = Yes c := by
      ext x
      exact ⟨fun ⟨y,h⟩ => (show y.val = x from h) ▸ y.property, fun h => ⟨⟨x,h⟩,rfl⟩⟩
    rw [k]
    simp only [Yes, c, Set.range_const]
  apply ContinuousLinearMap.ext
  intro x
  change Relational.project (V s f) x =
    V s ((LinearMap.range (Typical.put j c).toLinearMap).starProjection (V (-s) x))
  simp only [r]
  rw [project_at, LinearIsometry.norm_map, Untold.adj w,
    Submodule.starProjection_singleton, map_smul]
  rfl

def probability (test f : T.Space B) : ℝ :=
  ‖Relational.project test f‖ ^ 2 / ‖f‖ ^ 2

def gap (f : T.Space B) (s t : ℝ) : ℝ :=
  Real.sqrt (1 - T.probability B (T.evolve B t f) (T.evolve B s f))

theorem evolve_ne_zero {f : T.Space B} (hf : f ≠ 0) (t : ℝ) :
    T.evolve B t f ≠ 0 :=
  norm_ne_zero_iff.mp ((T.evolve_norm B t f).symm ▸ norm_ne_zero_iff.mpr hf)

theorem measured_gap {f : T.Space B} (hf : f ≠ 0) (s t : ℝ) :
    T.gap B f s t =
      ‖Relational.project (T.evolve B s f) - Relational.project (T.evolve B t f)‖ := by
  rw [gap, probability, project_born,
    transition (T.evolve_ne_zero B hf s) (T.evolve_ne_zero B hf t)]

theorem distinct_readings {f : T.Space B} (hf : f ≠ 0) {s t : ℝ} (hst : s ≠ t) :
    T.probability B (T.evolve B s f) (T.evolve B s f) = 1 ∧
    T.probability B (T.evolve B s f) (T.evolve B t f) < 1 := by
  simp only [probability, project_born]
  exact ⟨ray_same (T.evolve_ne_zero B hf s), ray_lt (T.evolve_ne_zero B hf t)
    (T.evolve_ne_zero B hf s) (T.separate B hf hst.symm)⟩

theorem relative_time (h : B.Decays) {f : T.Space B} (hf : f ≠ 0)
    {R : Type*} (t : R → ℝ) (bij : Function.Bijective t) :
    (∃ k, Pace.Fits (fun a b => T.gap B f (t a) (t b)) k t) ∧
    ∀ k (u : R → ℝ), Pace.Fits (fun a b => T.gap B f (t a) (t b)) k u →
      ∃ c d : ℝ, d ≠ 0 ∧ ∀ r, u r = c + d * t r := by
  simp only [T.measured_gap B hf]
  exact Untold.untold (T.geometry B) (Untold.far (T.geometry B) (T.leaves B h)
    (c := fun _ : Fin 1 => f) ⟨0,hf⟩) bij (Q := fun r => Relational.project (T.evolve B (t r) f))
    (fun _ => one_projection (T.geometry B) f _)

/-- The input to the calibration contains no time labels. Preparations
may be given with arbitrary nonzero normalizations and phases. -/
def readings {R : Type*} (Q : R → T.Space B) (a b : R) : ℝ :=
  Real.sqrt (1 - T.probability B (Q b) (Q a))

theorem calibrate (h : B.Decays) {f : ℝ → T.Space B} (hs : T.Solution B f)
    (hf : f 0 ≠ 0) {R : Type*} (Q : R → T.Space B) (t : R → ℝ)
    (bij : Function.Bijective t) (hq : ∀ r, ∃ z : ℂ, z ≠ 0 ∧ Q r = z • f (t r)) :
    (∃ k, Pace.Fits (T.readings B Q) k t) ∧
    ∀ k (u : R → ℝ), Pace.Fits (T.readings B Q) k u →
      ∃ c d : ℝ, d ≠ 0 ∧ ∀ r, u r = c + d * t r := by
  have e : T.readings B Q = fun a b => T.gap B (f 0) (t a) (t b) := by
    funext a b
    obtain ⟨z, hz, ha⟩ := hq a
    obtain ⟨w, hw, hb⟩ := hq b
    rw [readings, gap, probability, probability, project_born, project_born,
      ha, hb, ray_scale hz, ray_swap, ray_scale hw, ray_swap,
      (T.solution_iff B f).mp hs (t a), (T.solution_iff B f).mp hs (t b)]
  rw [e]
  exact T.relative_time B h hf t bij

#print axioms calibrate
#print axioms measured_gap
#print axioms distinct_readings
#print axioms relative_time
end DustEnergy.Towers
