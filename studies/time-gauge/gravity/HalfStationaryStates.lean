import HalfStationaryPhysical
import HalfMomentsRigidity

/-!
# Geometric order and normalized joint amplitudes

The variance measure need not be uniquely determined by its moments.
The linear functional is, on this polynomial domain.
-/
noncomputable section
namespace ADM.Quantum.Stationary
open TorusSpace Wheeler HJ Weight MeasureTheory
open HalfFock (P)
open HalfFock.Variance HalfFock.Moments
open scoped NNReal ComplexConjugate
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1300000

variable (u : Interaction) (r : Critical u) {J : Test u →ₗ[ℂ] ℂ}

theorem scalar_square (p : P) :
    scalarSection u (HalfFock.adj p * p) = OrderTest.square (scalarSection u p) := by
  apply OrderTest.ext
  intro z
  rw [scalar_at,OrderTest.square,OrderTest.times_val,OrderTest.adj_val,scalar_at]
  rfl

theorem scalar_positive (hp : SquarePositive J) :
    Positive (J.comp (scalarSection u)) := by
  intro p
  obtain ⟨c,hc,e⟩ := hp (scalarSection u p)
  rw [LinearMap.comp_apply,scalar_square,e]
  exact ⟨rfl,hc⟩

theorem scalar_invariant (hj : Joint u r J) : Invariant (J.comp (scalarSection u)) :=
  from_spatial u r hj

theorem scalar_normalized (hu : J (start _) = 1) :
    J.comp (scalarSection u) 1 = 1 := by
  rw [LinearMap.comp_apply,scalar_one,hu]

theorem profile_ordered {ℓ : P →ₗ[ℂ] ℂ} (hi : Invariant ℓ) (hp : Positive ℓ)
    {p : P} (h : ∀ f, OrderTest.Nonneg (p.val f)) : OrderTest.Nonneg (ℓ p) := by
  have hs : HalfFock.adj p = p := by
    apply HalfFock.ext
    intro f
    obtain ⟨c,_,hc⟩ := h f
    change conj (p.val f) = p.val f
    rw [hc,Complex.conj_ofReal]
  have he : conj (ℓ p) = ℓ p := by
    obtain ⟨μ,k,rfl⟩ := (representation ℓ).mp ⟨hi,hp⟩
    rw [mixture_apply,← integral_conj]
    simp only [← moment_adj,hs]
  refine ⟨(ℓ p).re,hi.ordered hp p ?_,Complex.ext rfl (Complex.conj_eq_iff_im.mp he)⟩
  intro f
  obtain ⟨c,hc,e⟩ := h f
  rwa [e,Complex.ofReal_re]

theorem ordered_lift {ℓ : P →ₗ[ℂ] ℂ} (hi : Invariant ℓ) (hp : Positive ℓ) :
    OrderPositive (ℓ.comp (surface u r)) :=
  fun _ h => profile_ordered hi hp (surface_order u r h)

theorem joint_lift {ℓ : P →ₗ[ℂ] ℂ} (hi : Invariant ℓ) :
    Joint u r (ℓ.comp (surface u r)) := by
  constructor
  · intro N p
    rw [LinearMap.comp_apply,normal_zero,map_zero]
  · intro X p
    rw [LinearMap.comp_apply,spatial_at,hi X]

theorem joint_ordered (hj : Joint u r J) : OrderPositive J ↔ SquarePositive J := by
  refine ⟨OrderPositive.squares,fun hp => ?_⟩
  have h := ordered_lift u r (scalar_invariant u r hj) (scalar_positive u hp)
  rwa [normal_factor u r (spatial_drops u r hj.2) hj.1] at h

theorem joint_states :
    Joint u r J ∧ OrderPositive J ∧ J (start _) = 1 ↔
      ∃ (μ : Measure ℝ≥0) (h : HasMoments μ), IsProbabilityMeasure μ ∧
        (mixture h).comp (surface u r) = J := by
  constructor
  · rintro ⟨hj,hp,hu⟩
    obtain ⟨μ,h,hm,e⟩ := (states (J.comp (scalarSection u))).mp
      ⟨scalar_invariant u r hj,scalar_positive u hp.squares,scalar_normalized u hu⟩
    exact ⟨μ,h,hm,by rw [e,normal_factor u r (spatial_drops u r hj.2) hj.1]⟩
  rintro ⟨μ,h,hm,rfl⟩
  refine ⟨joint_lift u r (mixture_invariant h),
    ordered_lift u r (mixture_invariant h) (mixture_positive h),?_⟩
  rw [LinearMap.comp_apply,surface_start,(mixture_normalized h).mpr hm]

/-- A single Gaussian sector at any standard deviation. -/
def gaussian (a : ℝ) : Test u →ₗ[ℂ] ℂ := (moment a).comp (surface u r)

theorem gaussian_state (a : ℝ) :
    Joint u r (gaussian u r a) ∧ OrderPositive (gaussian u r a) ∧
      gaussian u r a (start _) = 1 := by
  have hi : Invariant (moment a) := moment_D a
  have hp : Positive (moment a) := by
    intro p
    rw [moment_sq]
    exact ⟨rfl,sq_nonneg _⟩
  exact ⟨joint_lift u r hi,ordered_lift u r hi hp,
    by rw [gaussian,LinearMap.comp_apply,surface_start,moment_one]⟩

theorem gaussian_clock (a : ℝ) (f g : R) :
    gaussian u r a (Weight.insert (clock u f) (Weight.insert (clock u g) (start _))) =
      (a:ℂ)^2 * HalfFock.B f g := by
  rw [gaussian,LinearMap.comp_apply,surface_clock u r (clock u f) rfl,
    surface_clock u r (clock u g) rfl,surface_start,mul_one,moment_pair]

theorem gaussian_unit_probe (a : ℝ) :
    gaussian u r a (scalarSection u (HalfFock.field 1 ^ 2)) = (a:ℂ)^2 := by
  rw [gaussian,LinearMap.comp_apply,scalar_right,← poly_eval,poly_sq_unit,Polynomial.eval_X]

#print axioms scalar_positive
#print axioms profile_ordered
#print axioms joint_ordered
#print axioms joint_states
#print axioms gaussian_state
#print axioms gaussian_clock
#print axioms gaussian_unit_probe
end ADM.Quantum.Stationary
