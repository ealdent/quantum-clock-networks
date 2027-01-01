import MovingGaugeObstruction

/-! # Strict test for an everywhere positive metric coefficient -/
noncomputable section
namespace ADM.MovingGauge
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000

open MeasureTheory Slice.Pair
open scoped ComplexConjugate
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {T : Op (Lp ℂ 2 μ)} {x y : Lp ℂ 2 μ} {θ b : Ω → ℝ}

def Reads (T : Op (Lp ℂ 2 μ)) (θ : Ω → ℝ) : Prop :=
  ∀ v : Lp ℂ 2 μ, ⇑(T v) =ᵐ[μ] fun z => (θ z:ℂ) * v z

private theorem vol_integral (ht : Reads T θ)
    (hy : ⇑y =ᵐ[μ] fun z => (b z:ℂ) * x z) :
    Integrable (fun z => θ z * (1-θ z) * b z * Complex.normSq (x z)) μ ∧
    (⟪T (x-T x),y⟫_ℂ).re = ∫ z, θ z * (1-θ z) * b z * Complex.normSq (x z) ∂μ := by
  have hi := L2.integrable_inner (𝕜:=ℂ) (T (x - T x)) y
  have he : (fun z => RCLike.re ⟪T (x - T x) z,y z⟫_ℂ) =ᵐ[μ]
      fun z => θ z * (1 - θ z) * b z * Complex.normSq (x z) := by
    filter_upwards [ht (x-T x),ht x,hy,Lp.coeFn_sub x (T x)] with z h h' hb he
    change (⟪T (x-T x) z,y z⟫_ℂ).re = _
    rw [RCLike.inner_apply,h,he,Pi.sub_apply,h',hb,map_mul,map_sub,map_mul,
      Complex.conj_ofReal]
    have hc : (b z:ℂ) * x z * ((θ z:ℂ) * (conj (x z) - (θ z:ℂ) * conj (x z))) =
        ((θ z * (1-θ z) * b z * Complex.normSq (x z):ℝ) : ℂ) := by
      push_cast
      rw [← Complex.mul_conj]
      ring
    rw [hc,Complex.ofReal_re]
  rw [L2.inner_def]
  exact ⟨hi.re.congr he,(integral_re hi).symm.trans (integral_congr_ae he)⟩

theorem volume_positive (ht : Reads T θ) (he : ∀ᵐ z ∂μ, 0 < θ z ∧ θ z < 1)
    (hx : x ≠ 0) (hy : ⇑y =ᵐ[μ] fun z => (b z:ℂ) * x z) (hb : ∀ᵐ z ∂μ, 0 < b z) :
    0 < (⟪T (x-T x),y⟫_ℂ).re := by
  obtain ⟨hi,hi'⟩ := vol_integral ht hy
  rw [hi']
  have hp : 0 ≤ᶠ[ae μ] fun z => θ z * (1-θ z) * b z * Complex.normSq (x z) := by
    filter_upwards [he,hb] with z hz hb'
    exact mul_nonneg (mul_pos (mul_pos hz.1 (sub_pos.mpr hz.2)) hb').le
      (Complex.normSq_nonneg _)
  refine (integral_nonneg_of_ae hp).lt_of_ne' ?_
  intro hz
  apply hx
  apply Lp.ext
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hp hi).mp hz,he,hb,
    Lp.coeFn_zero ℂ 2 μ] with z h hz' h' h₀
  rw [h₀,Pi.zero_apply]
  by_contra hn
  exact (mul_pos (mul_pos (mul_pos hz'.1 (sub_pos.mpr hz'.2)) h')
    (Complex.normSq_pos.mpr hn)).ne' h

theorem volume_mono {y' : Lp ℂ 2 μ} {b' : Ω → ℝ} (ht : Reads T θ)
    (he : ∀ᵐ z ∂μ, 0 < θ z ∧ θ z < 1)
    (hy : ⇑y =ᵐ[μ] fun z => (b z:ℂ) * x z)
    (hy' : ⇑y' =ᵐ[μ] fun z => (b' z:ℂ) * x z)
    (hb : ∀ᵐ z ∂μ, b z ≤ b' z) :
    (⟪T (x-T x),y⟫_ℂ).re ≤ (⟪T (x-T x),y'⟫_ℂ).re := by
  obtain ⟨hi,hi'⟩ := vol_integral ht hy
  obtain ⟨hj,hj'⟩ := vol_integral ht hy'
  rw [hi',hj']
  refine integral_mono_ae hi hj ?_
  filter_upwards [he,hb] with z hz hb'
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb' (mul_pos hz.1 (sub_pos.mpr hz.2)).le) (Complex.normSq_nonneg _)

/-- One nonzero state rules out the weak spatial limit. The lower coefficient
can be chosen sample by sample. No uniform lower bound is required. -/
theorem no_relation {I : ℕ → Type} [∀ n, Fintype (I n)]
    (d : ∀ n, I n → Term T x) (hs : IsSelfAdjoint T)
    (ht : Reads T θ) (he : ∀ᵐ z ∂μ, 0 < θ z ∧ θ z < 1)
    (hx : x ≠ 0) (hy : ⇑y =ᵐ[μ] fun z => (b z:ℂ) * x z) (hb : ∀ᵐ z ∂μ, 0 < b z)
    (hdiv : ∀ᶠ n in atTop, ∃ b' : Ω → ℝ, (∀ᵐ z ∂μ, b z ≤ b' z) ∧
      ⇑(divergence (d n) x) =ᵐ[μ] fun z => (b' z:ℂ) * x z)
    {A B : Lp ℂ 2 μ → Lp ℂ 2 μ → Prop} (hA : Preserved T A) (hB : Preserved T B)
    {u v r s : Lp ℂ 2 μ} (h₁ : A x u) (h₂ : B x v) (h₃ : A v r) (h₄ : B u s) :
    ¬ Tendsto (fun n => ⟪T x,total (d n)⟫_ℂ) atTop (𝓝 ⟪T x,r-s⟫_ℂ) := by
  refine no_spatial_limit d hs (bracket_zero hs hA hB h₁ h₂ h₃ h₄)
    (volume_positive ht he hx hy hb) ?_
  filter_upwards [hdiv] with n hn
  obtain ⟨_,hal,hw⟩ := hn
  exact volume_mono ht he hy hw hal

#print axioms volume_positive
#print axioms no_relation
end ADM.MovingGauge
