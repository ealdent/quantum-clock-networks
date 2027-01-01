import ModularTime.AreaChordDisk

/-! The same chord attains both moments and the equality case determines
its probability weights. Applies to every measurable nonnegative random variable. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.DiskChord
open Real Set MeasureTheory
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

open Filter
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω → ℝ} {p d x y : ℝ}

theorem Data.forced_weight (h : Data μ T p d) (he : ∀ᵐ w ∂μ, T w = 0 ∨ T w = d) :
    μ.real {w | T w=d}=p := by
  have hm : MeasurableSet {w | T w=d} :=
    h.measurable (measurableSet_singleton d)
  have ha : (fun w => 1-cos (T w)) =ᵐ[μ]
      {w | T w=d}.indicator (fun _ => 1-cos d) := by
    have hn := h.angle.1.ne'
    filter_upwards [he] with w hw
    rcases hw with hw|hw
    · simp [indicator,hw,hn.symm]
    simp [indicator,hw]
  have hi := integral_congr_ae ha
  rw [integral_sub (integrable_const _) h.cos_int,h.real_part,integral_const,
    measureReal_univ_eq_one,one_smul,integral_indicator_const _ hm,smul_eq_mul] at hi
  apply mul_right_cancel₀ (gap_pos h.angle).ne'
  linarith only [hi]

theorem Data.both (h : Data μ T p d) (h₁ : Integrable T μ)
    (h₂ : Integrable (fun w => T w^2) μ) :
    p*d ≤ (∫ w, T w ∂μ) ∧ p*d^2 ≤ (∫ w, T w^2 ∂μ) ∧
    (((∫ w, T w ∂μ) = p*d ∨ (∫ w, T w^2 ∂μ) = p*d^2) ↔
     (∀ᵐ w ∂μ, T w=0 ∨ T w=d) ∧ μ.real {w | T w=d}=p) := by
  refine ⟨h.minimum linear h₁,h.minimum quadratic h₂,?_⟩
  have ha : (∫ w, T w ∂μ) = p*d ↔ ∀ᵐ w ∂μ, T w=0 ∨ T w=d := h.exact linear h₁
  have hb : (∫ w, T w^2 ∂μ) = p*d^2 ↔ ∀ᵐ w ∂μ, T w=0 ∨ T w=d := h.exact quadratic h₂
  rw [ha,hb,or_self]
  exact ⟨fun hi => ⟨hi,h.forced_weight hi⟩,And.left⟩

theorem sharp (hdisk : x^2+y^2 ≤ 1) :
    let p := mass x y
    ∃ d ∈ arc, p ∈ Icc (0:ℝ) 1 ∧ x=1-p+p*cos d ∧ y=p*sin d ∧
      ∀ T : Ω → ℝ, Measurable T → (∀ᵐ w ∂μ, 0 ≤ T w) →
      (∫ w, cos (T w) ∂μ)=x → (∫ w, sin (T w) ∂μ)=y →
      ∀ c : Cost, Integrable (fun w => c.f (T w)) μ →
        p*c.f d ≤ (∫ w, c.f (T w) ∂μ) ∧
        ((∫ w, c.f (T w) ∂μ) = p*c.f d ↔ ∀ᵐ w ∂μ, T w=0 ∨ T w=d) := by
  obtain ⟨hp,d,hd,hx,hy⟩ := disk hdisk
  refine ⟨d,hd,hp,hx,hy,?_⟩
  intro T hT h₀ hc hs c hi
  have h : Data μ T (mass x y) d := ⟨hT,h₀,hd,hp,hc.trans hx,hs.trans hy⟩
  exact ⟨h.minimum c hi,h.exact c hi⟩

end ModularTime.Gowdy.HistoryReader.DiskChord
