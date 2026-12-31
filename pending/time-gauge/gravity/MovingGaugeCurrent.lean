import MovingGaugeFatou

/-! # Spatial form test for measured probability densities

The spatial coefficients can depend arbitrarily on the configuration.
Their action on one vector is required. There is no uniform bound on the
sequence or moment assumption on its limit. -/
noncomputable section
namespace ADM.MovingGauge
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open MeasureTheory Slice.Pair
open scoped ComplexConjugate
variable {X Ω : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace Ω] {μ : Measure Ω} {x : Lp ℂ 2 μ}
    {m : C(X,ℝ) →L[ℝ] Op (Lp ℂ 2 μ)} {f : C(X,ℝ)}
    {ι : Type} [Fintype ι]

namespace Smear

def work (d : ι → Smear m f x) (a : ι → Ω → ℝ) (z : Ω) (p : X) :=
  ∑ i, a i z * (d i).b p

omit [CompactSpace X] in
theorem work_continuous (d : ι → Smear m f x) (a : ι → Ω → ℝ) (z : Ω) :
    Continuous (work d a z) := continuous_finset_sum _ fun i _ =>
  continuous_const.mul (d i).b.continuous

variable [MeasurableSpace X] [OpensMeasurableSpace X]
    {ν : Ω → Measure X} [∀ z, IsProbabilityMeasure (ν z)]

def cost (ν : Ω → Measure X) (d : ι → Smear m f x) (a : ι → Ω → ℝ) (z : Ω) : ℝ :=
  ∫ p, work d a z p * Complex.normSq (x z) ∂ν z

private theorem cost_eq (d : ι → Smear m f x) (a : ι → Ω → ℝ)
    (hm : ∀ g, Reads (m g) (fun z => ∫ p, g p ∂ν z))
    (ha : ∀ i, ⇑(d i).weight =ᵐ[μ] fun z => (a i z:ℂ) * x z) :
    cost ν d a =ᵐ[μ] fun z => ∑ i, (⟪(m (d i).b x) z,(d i).weight z⟫_ℂ).re := by
  filter_upwards [ae_all_iff.mpr ha,ae_all_iff.mpr (fun i => hm (d i).b x)]
    with z hz he
  have hi (i : ι) : Integrable (fun p => a i z * (d i).b p * Complex.normSq (x z)) (ν z) :=
    ((continuous_const.mul (d i).b.continuous).mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp only [cost,work,Finset.sum_mul]
  rw [integral_finset_sum _ (fun i _ => hi i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_mul_const,integral_const_mul,he i,hz i,RCLike.inner_apply]
  have hw : (a i z:ℂ) * x z * conj (((∫ p, (d i).b p ∂ν z : ℝ):ℂ) * x z) =
      ((a i z * (∫ p, (d i).b p ∂ν z) * Complex.normSq (x z):ℝ) : ℂ) := by
    push_cast
    rw [map_mul,Complex.conj_ofReal,← Complex.mul_conj]
    ring
  rw [hw,Complex.ofReal_re]

theorem current (d : ι → Smear m f x) (a : ι → Ω → ℝ)
    (hm : ∀ g, Reads (m g) (fun z => ∫ p, g p ∂ν z))
    (ht : IsSelfAdjoint (m f))
    (ha : ∀ i, ⇑(d i).weight =ᵐ[μ] fun z => (a i z:ℂ) * x z) :
    Integrable (cost ν d a) μ ∧
      (∫ z, cost ν d a z ∂μ) = 2*(∑ i, (d i).value).re := by
  have hi (i : ι) := L2.integrable_inner (𝕜:=ℂ) (m (d i).b x) (d i).weight
  have hr (i : ι) : Integrable (fun z => (⟪(m (d i).b x) z,(d i).weight z⟫_ℂ).re) μ :=
    (hi i).re
  have he := cost_eq d a hm ha
  refine ⟨(integrable_finset_sum _ (fun i _ => hr i)).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_finset_sum _ (fun i _ => hr i),real_sum d ht]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [L2.inner_def]
  exact integral_re (hi i)

variable [∀ z, (ν z).IsOpenPosMeasure] {I : ℕ → Type} [∀ n, Fintype (I n)]

/-- Pointwise convergence of nonnegative classical responses suffices,
even when the limiting response has no integrable envelope on Ω. -/
theorem no_limit (d : ∀ n, I n → Smear m f x) (a : ∀ n, I n → Ω → ℝ)
    (hm : ∀ g, Reads (m g) (fun z => ∫ p, g p ∂ν z))
    (ht : IsSelfAdjoint (m f)) (hx : x ≠ 0)
    (ha : ∀ n i, ⇑(d n i).weight =ᵐ[μ] fun z => (a n i z:ℂ) * x z)
    (hp : ∀ᵐ z ∂μ, ∀ n p, 0 ≤ work (d n) (a n) z p)
    (he : ∀ᵐ z ∂μ, ∃ g : C(X,ℝ), (∃ p, 0 < g p) ∧
      ∀ p, Tendsto (fun n => work (d n) (a n) z p) atTop (𝓝 (g p)))
    {w : ℂ} (hw : w.re = 0) :
    ¬ Tendsto (fun n => ∑ i, (d n i).value) atTop (𝓝 w) := by
  intro h
  have hh (n : ℕ) := current (d n) (a n) hm ht (ha n)
  have h₁ (n : ℕ) : 0 ≤ᵐ[μ] cost ν (d n) (a n) := by
    filter_upwards [hp] with z hz
    exact integral_nonneg fun p => mul_nonneg (hz n p) (Complex.normSq_nonneg _)
  have h₂ : Tendsto (fun n => ∫ z, cost ν (d n) (a n) z ∂μ) atTop (𝓝 0) := by
    simp_rw [fun n => (hh n).2]
    simpa only [Function.comp_def,hw,mul_zero] using
      (Complex.continuous_re.continuousAt.tendsto.comp h).const_mul 2
  have hz := fatou_zero (fun n => (hh n).1) h₁ h₂
  apply hx
  apply Lp.ext
  filter_upwards [hz,hp,he,Lp.coeFn_zero ℂ 2 μ] with z hz hp he h₀
  rw [h₀,Pi.zero_apply]
  by_contra hn
  obtain ⟨g,⟨p,hp'⟩,hg⟩ := he
  have ht' := fatou_strict (ν:=ν z)
    (F:=fun n p => work (d n) (a n) z p * Complex.normSq (x z))
    (f:=fun p => g p * Complex.normSq (x z))
    (fun n => (work_continuous (d n) (a n) z).mul continuous_const)
    (fun n p => mul_nonneg (hp n p) (Complex.normSq_nonneg _))
    (g.continuous.mul continuous_const) (fun p => (hg p).mul_const _)
    ⟨p,mul_pos hp' (Complex.normSq_pos.mpr hn)⟩
  exact ht'.ne' hz

end Smear

#print axioms Smear.current
#print axioms Smear.no_limit
end ADM.MovingGauge
