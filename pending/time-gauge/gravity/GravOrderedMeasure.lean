import GravOrderedCut

/-! A two-variable Haviland theorem for real polynomial tests on K.
The compact approximants preserve the prescribed moments, including mixed moments. -/
noncomputable section
namespace ADM.Quantum.GravStationary.Ordered
open Polynomial HalfFock.Moments MeasureTheory
open scoped NNReal CompactlySupported
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1300000

open Filter Topology
open scoped ENNReal

def Compared (L : RealPoly →ₗ[ℝ] ℝ) (μ : Measure K) : Prop :=
  ∀ (p q : RealPoly) (f : C_c(K,ℝ)),
    (∀ x : K, atR x p ≤ f x) → (∀ x : K, f x ≤ atR x q) →
    L p ≤ ∫ x, f x ∂μ ∧ (∫ x, f x ∂μ) ≤ L q

variable {L : RealPoly →ₗ[ℝ] ℝ} {μ : Measure K} {p : RealPoly}

theorem cut_integrals (hc : Compared L μ) (hp : OnK p) :
    Tendsto (fun k => ∫ x, cut hp k x ∂μ) atTop (𝓝 (L p)) := by
  have h (k : ℕ) : L p - rate k * L (p*rho) ≤ ∫ x, cut hp k x ∂μ ∧
      (∫ x, cut hp k x ∂μ) ≤ L p := by
    have h := hc (p-rate k • (p*rho)) p (cut hp k) (fun x => by
      rw [map_sub,atR_smul]
      exact le_max_right _ _) (fun x => by
      have ht : 0 ≤ atR x (p*rho) := by rw [map_mul]; exact mul_nonneg (hp x) (rho_nonneg x)
      exact max_le (hp x) (sub_le_self _ (mul_nonneg (by unfold rate; positivity) ht)))
    rwa [map_sub,map_smul,smul_eq_mul] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
    (fun k => (h k).1) (fun k => (h k).2)
  simpa using (tendsto_const_nhds (x := L p)).sub (rate_zero.mul_const (L (p*rho)))


theorem positive_moment [IsFiniteMeasureOnCompacts μ]
    (hc : Compared L μ) (hp : OnK p) :
    Integrable (fun x => atR x p) μ ∧ (∫ x, atR x p ∂μ) = L p := by
  have hi (k : ℕ) : Integrable (cut hp k) μ :=
    (cut hp k).continuous.integrable_of_hasCompactSupport (cut hp k).hasCompactSupport
  have ht := ENNReal.tendsto_ofReal (cut_integrals hc hp)
  have he (k : ℕ) : ENNReal.ofReal (∫ x, cut hp k x ∂μ) =
      ∫⁻ x, ENNReal.ofReal (cut hp k x) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal (hi k) (Eventually.of_forall (cut_nonneg hp k))
  simp only [he] at ht
  have hm := lintegral_tendsto_of_tendsto_of_monotone (μ := μ)
    (f := fun k x => ENNReal.ofReal (cut hp k x)) (F := fun x => ENNReal.ofReal (atR x p))
    (fun k => (hi k).aemeasurable.ennreal_ofReal)
    (Eventually.of_forall fun x => fun _ _ h => ENNReal.ofReal_le_ofReal (cut_mono hp x h))
    (Eventually.of_forall fun x => ENNReal.tendsto_ofReal (cut_limit hp x))
  have hlim := tendsto_nhds_unique hm ht
  have hn : (0 : K → ℝ) ≤ᵐ[μ] (fun x => atR x p) := Eventually.of_forall hp
  have hit : Integrable (fun x => atR x p) μ := by
    refine ⟨(atR_continuous p).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal hn,hlim]
    exact ENNReal.ofReal_lt_top
  exact ⟨hit,tendsto_nhds_unique (integral_tendsto_of_tendsto_of_monotone
    (f := fun k x => cut hp k x) hi hit (Eventually.of_forall (cut_mono hp))
    (Eventually.of_forall (cut_limit hp))) (cut_integrals hc hp)⟩

theorem haviland (L : RealPoly →ₗ[ℝ] ℝ) (hL : ∀ p, OnK p → 0 ≤ L p) :
    ∃ μ : Measure K, ∀ p : RealPoly,
      Integrable (fun x => atR x p) μ ∧ (∫ x, atR x p ∂μ) = L p := by
  obtain ⟨μ,hμ,hc⟩ := compare L hL
  letI := hμ
  refine ⟨μ,fun p => ?_⟩
  obtain ⟨hi,he⟩ := positive_moment hc (cushioned_positive p)
  obtain ⟨hj,hf⟩ := positive_moment hc (cushion_positive p)
  have hi' : Integrable (fun x => atR x p) μ := by
    have d := hi.sub hj
    change Integrable (fun x => atR x ((1+p^2)+p) - atR x (1+p^2)) μ at d
    simpa only [map_add,add_sub_cancel_left] using d
  simp only [map_add _ (1+p^2) p] at he
  rw [integral_add hj hi',hf] at he
  exact ⟨hi',add_left_cancel he⟩

#print axioms haviland
end ADM.Quantum.GravStationary.Ordered
