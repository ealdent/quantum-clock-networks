import GraphKinematicsNormal

/-! # Summable strip tests exclude arbitrarily fast spatial decay -/
noncomputable section
namespace ADM.GraphKinematics
open Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000

open scoped ComplexConjugate

open MeasureTheory
variable {Ω ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} [Countable ι]

/-- A sequence of nonnegative integrable signals has only finitely many
large values almost everywhere, with arbitrary positive sample threshold. -/
theorem signal_limit {Y : ι → Ω → ℝ}
    (h : ∀ i, Integrable (Y i) μ) (hn : ∀ i, 0 ≤ᵐ[μ] Y i)
    (hs : Summable (fun i => ∫ z, Y i z ∂μ)) :
    ∀ᵐ z ∂μ, Tendsto (fun i => Y i z) cofinite (𝓝 0) := by
  have hm (i : ι) : AEMeasurable (fun z => ENNReal.ofReal (Y i z)) μ :=
    (h i).aemeasurable.ennreal_ofReal
  have hb : (∫⁻ z, ∑' i, ENNReal.ofReal (Y i z) ∂μ) ≠ ⊤ := by
    rw [lintegral_tsum hm]
    simp_rw [← fun i => ofReal_integral_eq_lintegral_ofReal (h i) (hn i)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => integral_nonneg_of_ae (hn i)) hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.ennreal_tsum hm) hb,ae_all_iff.mpr hn] with z hz hv
  have hs' := (ENNReal.tsum_coe_ne_top_iff_summable_coe
    (f:=fun i => (Y i z).toNNReal)).mp hz.ne
  have hp (i : ι) : 0 ≤ Y i z := hv i
  simpa only [Real.coe_toNNReal _ (hp _)] using hs'.tendsto_cofinite_zero

variable {D E : Type} [CommRing D] [Algebra ℂ D] [StarRing D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]


namespace Positions
variable (s : Positions D E) (q : Tensor D) (W : s.Potential) {H : s.Operator}

theorem contact_bound (h : s.Develops q W H) {a : D} (ha : star a = a) (b : D) :
    ‖s.mean (q.G a b)‖ ≤ ‖H (s.insertion a) - W.V a‖ * ‖s.J b‖ := by
  have hm := norm_inner_le_norm (𝕜:=ℂ) (H (s.insertion a) - W.V a) (s.J b)
  rw [inner_sub_left,Develops.eval s q W h,ha,add_sub_cancel_right] at hm
  exact hm

/-- βᵢ can be a signed smoothed step of height O(δᵢ) in the i-th
position. Its mixed contact Yᵢ is nonnegative and bounded below in the
strip by λ(z)>0. No moment of the reciprocal threshold is needed. -/
theorem strip (h : s.Develops q W H) (a β : ι → D) (ha : ∀ i, star (a i) = a i)
    (hs : Summable (fun i => ‖H (s.insertion (a i)) - W.V (a i)‖ * ‖s.J (β i)‖))
    {Y : ι → Ω → ℝ}
    (hi : ∀ i, Integrable (Y i) μ) (hn : ∀ i, 0 ≤ᵐ[μ] Y i)
    (he : ∀ i, (∫ z, Y i z ∂μ) = (s.mean (q.G (a i) (β i))).re)
    {F : ι → Ω → ℝ} {δ : ι → ℝ}
    (hl : ∀ᵐ z ∂μ, ∃ l : ℝ, 0 < l ∧ ∀ i, |F i z| ≤ δ i → l ≤ Y i z) :
    ∀ᵐ z ∂μ, ∀ᶠ i in cofinite, δ i < |F i z| := by
  have hy : Summable (fun i => ∫ z, Y i z ∂μ) := by
    apply hs.of_nonneg_of_le (fun i => integral_nonneg_of_ae (hn i))
    intro i
    rw [he]
    exact (Complex.re_le_norm _).trans (s.contact_bound q W h (ha i) _)
  filter_upwards [signal_limit hi hn hy,hl] with z hz hq
  obtain ⟨l,hp,hq⟩ := hq
  filter_upwards [hz.eventually_lt_const hp] with i hu
  exact lt_of_not_ge fun ht => hu.not_ge (hq i ht)

end Positions
#print axioms signal_limit
#print axioms Positions.contact_bound
#print axioms Positions.strip
end ADM.GraphKinematics
