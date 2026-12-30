import GravStationaryQuotient

/-!
# Positive amplitudes with a prescribed gravitational value

The eigenvalue condition on the dual amplitude continues to hold
with arbitrary polynomial factors inserted. This is stronger than
specifying a mean value of the gravitational observable.
-/
noncomputable section
namespace ADM.Quantum.GravStationary
open TorusSpace Wheeler HJ Weight
open Half (generator Low)
open HalfFock (P)
open Stationary (Critical)
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1200000

open Polynomial MeasureTheory
open HalfFock.Moments HalfFock.Variance
open scoped NNReal

variable (u : Interaction) (r : Critical u) (w : ℝ)

def Sharp (J : Test u →ₗ[ℂ] ℂ) : Prop :=
  ∀ p, J (theta u p) = (w:ℂ) • J p

variable {J : Test u →ₗ[ℂ] ℂ}

theorem sharp_reconstruct (hj : Joint u r J) (hw : Sharp u w J) :
    (J.comp (scalarSection u)).comp (surface u r w) = J := by
  obtain ⟨F,rfl,_⟩ := factor_at u r w hj hw
  apply LinearMap.ext
  intro p
  rw [LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.comp_apply,physical_scalar,
    LinearMap.comp_apply,physical_at]

theorem scalar_invariant (hj : Joint u r J) : Invariant (J.comp (scalarSection u)) :=
  Stationary.scalar_invariant u r (old_joint u r hj 0)

theorem scalar_positive (hp : SquarePositive J) : Positive (J.comp (scalarSection u)) := by
  have h0 : SquarePositive (J.comp (lift u 0)) := by
    intro p
    exact hp (lift u 0 p)
  exact Stationary.scalar_positive u h0

theorem ordered_lift {ℓ : P →ₗ[ℂ] ℂ} (hi : Invariant ℓ) (hp : Positive ℓ) :
    OrderPositive (ℓ.comp (surface u r w)) :=
  fun _ h => Stationary.profile_ordered hi hp (surface_order u r w h)

theorem joint_lift {ℓ : P →ₗ[ℂ] ℂ} (hi : Invariant ℓ) :
    Joint u r (ℓ.comp (surface u r w)) := by
  constructor
  · intro N p
    rw [LinearMap.comp_apply,normal_zero,map_zero]
  · intro X p
    rw [LinearMap.comp_apply,spatial_at,hi X]

theorem sharp_lift (ℓ : P →ₗ[ℂ] ℂ) : Sharp u w (ℓ.comp (surface u r w)) := by
  intro p
  rw [LinearMap.comp_apply,surface_theta,map_smul,LinearMap.comp_apply]

theorem sharp_ordered (hj : Joint u r J) (hw : Sharp u w J) :
    OrderPositive J ↔ SquarePositive J := by
  refine ⟨OrderPositive.squares,fun hp => ?_⟩
  have h := ordered_lift u r w (scalar_invariant u r hj) (scalar_positive u hp)
  rwa [sharp_reconstruct u r w hj hw] at h

theorem sharp_states :
    Joint u r J ∧ Sharp u w J ∧ OrderPositive J ∧ J (start _) = 1 ↔
      ∃ (μ : Measure ℝ≥0) (h : HasMoments μ), IsProbabilityMeasure μ ∧
        (mixture h).comp (surface u r w) = J := by
  constructor
  · rintro ⟨hj,hw,hp,hu⟩
    have h1 : J.comp (scalarSection u) 1 = 1 := by rw [LinearMap.comp_apply,scalar_one,hu]
    obtain ⟨μ,h,hm,e⟩ := (states (J.comp (scalarSection u))).mp
      ⟨scalar_invariant u r hj,scalar_positive u hp.squares,h1⟩
    exact ⟨μ,h,hm,by rw [e,sharp_reconstruct u r w hj hw]⟩
  rintro ⟨μ,h,hm,rfl⟩
  refine ⟨joint_lift u r w (mixture_invariant h),sharp_lift u r w _,
    ordered_lift u r w (mixture_invariant h) (mixture_positive h),?_⟩
  rw [LinearMap.comp_apply,surface_start,(mixture_normalized h).mpr hm]

/-- The parameter a is the standard deviation, so the inner variable is a². -/
def gaussian (a : ℝ) : Test u →ₗ[ℂ] ℂ := (moment a).comp (surface u r w)

theorem gaussian_state (a : ℝ) : Joint u r (gaussian u r w a) ∧
    Sharp u w (gaussian u r w a) ∧ OrderPositive (gaussian u r w a) ∧
    gaussian u r w a (start _) = 1 := by
  have hi : Invariant (moment a) := moment_D a
  have hp : Positive (moment a) := by
    intro p
    rw [moment_sq]
    exact ⟨rfl,sq_nonneg _⟩
  exact ⟨joint_lift u r w hi,sharp_lift u r w _,ordered_lift u r w hi hp,
    by rw [gaussian,LinearMap.comp_apply,surface_start,moment_one]⟩

theorem gaussian_eval (a : ℝ) (p : Test u) :
    gaussian u r w a p = ((universal u r p).eval (C (w:ℂ))).eval ((a:ℂ)^2) := by
  rw [universal_eval,physical_at,poly_eval]
  rfl

theorem gaussian_lift (a : ℝ) (n : ℕ) (p : Stationary.Test u) :
    gaussian u r w a (lift u n p) = (w:ℂ)^n * Stationary.gaussian u r a p := by
  rw [gaussian,LinearMap.comp_apply,surface_lift,map_smul,smul_eq_mul]
  rfl

theorem gaussian_pair (a : ℝ) (n : ℕ) (f g : R) :
    gaussian u r w a (lift u n (Stationary.scalarSection u (HalfFock.field f * HalfFock.field g))) =
      (w:ℂ)^n * ((a:ℂ)^2 * HalfFock.B f g) := by
  rw [gaussian_lift,Stationary.gaussian,LinearMap.comp_apply,Stationary.scalar_right,moment_pair]

#print axioms sharp_reconstruct
#print axioms sharp_ordered
#print axioms sharp_states
#print axioms gaussian_state
#print axioms gaussian_eval
#print axioms gaussian_pair
end ADM.Quantum.GravStationary
