import GravOrderedExposed
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! The extreme ordered rays are precisely the fixed Gaussian pairs.
The argument ranges over all decompositions inside the joint ordered cone. -/
noncomputable section
namespace ADM.Quantum.GravStationary.Ordered
open Polynomial MeasureTheory Weight
open Stationary (Critical)
open scoped NNReal
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1300000

variable (u : Interaction) (r : Critical u) {μ ν : Measure K}


/-- A normalized amplitude spans an extreme ray if each positive summand
is proportional to it. Its coefficient is necessarily its value on the unit. -/
def Extreme (J : Test u →ₗ[ℂ] ℂ) : Prop :=
  ∀ A B : Test u →ₗ[ℂ] ℂ, Joint u r A → OrderPositive A → Joint u r B → OrderPositive B →
    A + B = J → A = A (start _) • J

theorem gaussian_extreme (a : K) : Extreme u r (gaussian u r a.2 (Real.sqrt a.1)) := by
  intro A B hA hp hB hq he
  obtain ⟨μ,h,rfl⟩ := (representation u r A).mp ⟨hA,hp⟩
  obtain ⟨ν,k,rfl⟩ := (representation u r B).mp ⟨hB,hq⟩
  have h0 := LinearMap.congr_fun he (realTest u (gap a))
  rw [LinearMap.add_apply,gaussian_gap] at h0
  have ht := congrArg Complex.re h0
  rw [Complex.add_re,Complex.zero_re] at ht
  apply mixture_single
  rw [← gap_support u r h a]
  linarith [gap_nonneg u r h a,gap_nonneg u r k a]

theorem restrict_moments (h : MixedMoments μ) (s : Set K) : MixedMoments (μ.restrict s) :=
  fun m j => (h m j).restrict

theorem split_law (h : MixedMoments μ) {s : Set K} (hs : MeasurableSet s) :
    mixture u r (restrict_moments h s) + mixture u r (restrict_moments h sᶜ) =
      mixture u r h := by
  ext1 p
  rw [LinearMap.add_apply,mixture_apply,mixture_apply,mixture_apply]
  exact integral_add_compl hs (gaussian_integrable u r h p)

theorem constant_test (h : MixedMoments μ) (he : Extreme u r (mixture u r h))
    (p : Test u) :
    (fun x : K => gaussian u r x.2 (Real.sqrt x.1) p) =ᵐ[μ] fun _ => mixture u r h p := by
  letI := h.finite
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ (gaussian_integrable u r h p)
    (integrable_const _) fun s hs _ => ?_
  have he' := LinearMap.congr_fun (he _ _
    (mixture_joint u r (restrict_moments h s)) (mixture_ordered u r _)
    (mixture_joint u r (restrict_moments h sᶜ)) (mixture_ordered u r _) (split_law u r h hs)) p
  rw [LinearMap.smul_apply,mixture_apply,mixture_apply,smul_eq_mul,← integral_mul_const] at he'
  refine he'.trans ?_
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    dsimp only
    rw [(gaussian_state u r x.2 (Real.sqrt x.1)).2.2.2,one_mul]

theorem concentrated (h : MixedMoments μ) [IsProbabilityMeasure μ]
    (he : Extreme u r (mixture u r h)) : ∃ a : K, ∀ᵐ x ∂μ, x = a := by
  have h0 := (constant_test u r h he (realTest u (C X))).and
    (constant_test u r h he (realTest u X))
  obtain ⟨a,ha⟩ := h0.exists
  refine ⟨a,?_⟩
  filter_upwards [h0] with x hx
  have ht := hx.1.trans ha.1.symm
  have hw := hx.2.trans ha.2.symm
  dsimp only at ht hw
  simp only [gaussian_realTest,atR_def,eval_C,eval_X,Complex.ofReal_inj] at ht hw
  exact Prod.ext (NNReal.eq ht) hw

theorem extreme_iff {J : Test u →ₗ[ℂ] ℂ}
    (hj : Joint u r J) (hp : OrderPositive J) (hn : J (start _) = 1) :
    Extreme u r J ↔ ∃ a : K, J = gaussian u r a.2 (Real.sqrt a.1) := by
  constructor
  · intro he
    obtain ⟨μ,h,rfl⟩ := (representation u r J).mp ⟨hj,hp⟩
    letI := (mixture_normalized u r h).mp hn
    obtain ⟨a,ha⟩ := concentrated u r h he
    refine ⟨a,?_⟩
    simpa only [hn,one_smul] using mixture_single u r h a ha
  rintro ⟨a,rfl⟩
  exact gaussian_extreme u r a

#print axioms constant_test
#print axioms concentrated
#print axioms extreme_iff
end ADM.Quantum.GravStationary.Ordered
