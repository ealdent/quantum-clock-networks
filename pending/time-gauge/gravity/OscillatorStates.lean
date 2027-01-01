import OscillatorImplementation
import OscillatorNoise
import OscillatorDomain
import HalfStationarySeparation

/-! # Extension and selection for the original geometric-order Gaussian readings

Normal constraints still annihilate the old surface. The separate
response generator acts on its Gaussian representation.
-/
noncomputable section
namespace ADM.Quantum.Stationary.Response

open TorusSpace HalfFock HalfFock.Oscillator
open scoped InnerProductSpace
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2200

variable (u : Interaction) (r : Critical u)

/-- Matching all coordinate characteristic series of the ADM tests,
positive Weyl kernel and invariance under every local rotation. -/
structure Extends (a κ s : ℝ) : Prop where
  positive : Oscillator.Positive κ s
  stationary : ∀ L X Y, twisted κ s
    (rotate (Real.sqrt κ) L X).1 (rotate (Real.sqrt κ) L X).2
    (rotate (Real.sqrt κ) L Y).1 (rotate (Real.sqrt κ) L Y).2 =
    twisted κ s X.1 X.2 Y.1 Y.2
  moments : ∀ f, HasSum (fun n => coefficient (-Complex.I) n *
    gaussian u r a (scalarSection u (HalfFock.field f ^ n))) (chi κ s f 0)

theorem old_series (a : ℝ) (f : R) :
    HasSum (fun n => coefficient (-Complex.I) n *
      gaussian u r a (scalarSection u (HalfFock.field f ^ n))) (Variance.phase a f 1) := by
  simpa only [gaussian,LinearMap.comp_apply,scalar_right,mul_one] using
    Variance.phase_series a f 1

theorem extends_iff (a κ s : ℝ) :
    Extends u r a κ s ↔ 0 < κ ∧ floorVariance (Real.sqrt κ) ≤ s ∧ s = a^2 := by
  constructor
  · intro h
    obtain ⟨hk,hs⟩ := (positive_iff _ _).mp h.positive
    refine ⟨hk,hs,?_⟩
    have he := (h.moments 1).unique (old_series u r a 1)
    have hn := (floor_pos (Real.sqrt_pos.mpr hk)).le.trans hs
    rw [chi_coordinate κ hn,Variance.phase_vacuum,Variance.phase_vacuum,
      Real.sq_sqrt hn,one_pow,avg_one,Complex.ofReal_inj,Real.exp_eq_exp] at he
    linarith
  · rintro ⟨hk,hs,rfl⟩
    refine ⟨(positive_iff _ _).mpr ⟨hk,hs⟩,?_,?_⟩
    · intro L X Y
      have e := rotate_twisted (Real.sqrt_pos.mpr hk) L (a^2) X Y
      rwa [Real.sq_sqrt hk.le] at e
    · intro f
      rw [chi_coordinate κ (sq_nonneg a),Variance.phase_vacuum,Real.sq_sqrt (sq_nonneg a),
        ←Variance.phase_vacuum]
      exact old_series u r a f

/-- A single Hilbert-space realization of all the finite matrices. -/
theorem Extends.realized {a κ s : ℝ} (h : Extends u r a κ s) (f g v w : R) :
    ⟪Noise.action (Real.sqrt κ) s f g Noise.seed,Noise.action (Real.sqrt κ) s v w Noise.seed⟫_ℂ =
      twisted κ s f g v w := by
  obtain ⟨hk,hs,_⟩ := (extends_iff _ _ _ _ _).mp h
  have e := Noise.gram (Real.sqrt_pos.mpr hk) hs f g v w
  rwa [Real.sq_sqrt hk.le] at e

def project (m : ℝ) : Test u →ₗ[ℂ] P :=
  (Variance.rescale (amp m)).toLinearMap.comp (surface u r)

theorem project_clock (m : ℝ) (f : R) (p : Test u) :
    project u r m (Weight.insert (Stationary.clock u f) p) =
      position m f (project u r m p) := by
  change Variance.rescale _ (surface _ _ _) = position _ _ (Variance.rescale _ _)
  rw [surface_clock u r (Stationary.clock u f) rfl,scaled_position]

theorem project_normal (m : ℝ) (N : R) (p : Test u) :
    project u r m (normalOp u N p) = 0 := by
  change Variance.rescale _ (surface _ _ _) = 0
  rw [normal_zero u r,map_zero]

theorem project_spatial (m : ℝ) (X : Vec R) (p : Test u) :
    project u r m (spatialOp u r X p) = HalfFock.D X (project u r m p) := by
  change Variance.rescale _ (surface _ _ _) = HalfFock.D _ (Variance.rescale _ _)
  rw [spatial_at,Variance.rescale_D]

theorem project_vacuum (m : ℝ) (p : Test u) :
    ⟪embed 1,embed (project u r m p)⟫_ℂ = gaussian u r (amp m) p :=
  old_moments m _

/-- A positive ground implementation on any common domain fixing the
single unit-profile reading selects the old *entire* Gaussian functional. -/
theorem selected_state {A E : Type} [AddCommGroup A] [Module ℂ A]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (F : Pair A E) {G : Module.End ℂ A} {κ a : ℝ}
    (hi : F.Implements κ G) (hp : F.Nonnegative G)
    (hm : gaussian u r a (scalarSection u (HalfFock.field 1 ^ 2)) = (‖F.q‖^2:ℝ)) :
    0 < κ ∧ ∀ p, gaussian u r a p =
      ⟪embed 1,embed (project u r (Real.sqrt κ) p)⟫_ℂ := by
  have hk := hi.stationary.positive
  refine ⟨hk,fun p => ?_⟩
  have hv := (hi.ground hp (Real.sqrt_pos.mpr hk) (Real.sq_sqrt hk.le)).1
  rw [gaussian_unit_probe,hv,←amp_sq (Real.sqrt_pos.mpr hk),Complex.ofReal_pow] at hm
  rw [project_vacuum,gaussian_eval,gaussian_eval,hm]

theorem floor_extension {m : ℝ} (hm : 0 < m) :
    Extends u r (amp m) (m^2) (floorVariance m) := by
  rw [extends_iff,Real.sqrt_sq hm.le,amp_sq hm]
  exact ⟨sq_pos_of_pos hm,le_rfl,rfl⟩

theorem many_extensions {m : ℝ} (hm : 0 < m) {s : ℝ} (hs : floorVariance m < s) :
    Extends u r (Real.sqrt s) (m^2) s ∧ gaussian u r (Real.sqrt s) ≠ gaussian u r (amp m) := by
  have hn := (floor_pos hm).le.trans hs.le
  rw [extends_iff,Real.sqrt_sq hm.le,Real.sq_sqrt hn]
  refine ⟨⟨sq_pos_of_pos hm,hs.le,rfl⟩,fun he => ?_⟩
  have e := LinearMap.congr_fun he (scalarSection u (HalfFock.field 1 ^ 2))
  rw [gaussian_unit_probe,gaussian_unit_probe,←Complex.ofReal_pow,←Complex.ofReal_pow,
    Real.sq_sqrt hn,amp_sq hm,Complex.ofReal_inj] at e
  exact hs.ne e.symm

#print axioms extends_iff
#print axioms Extends.realized
#print axioms project_clock
#print axioms project_normal
#print axioms project_spatial
#print axioms selected_state
#print axioms floor_extension
#print axioms many_extensions
end ADM.Quantum.Stationary.Response
