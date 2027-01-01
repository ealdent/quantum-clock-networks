import ModularTime.AreaBandLaw

/-! Conditional mean price and equality for an arbitrary extra random cost.
No independence is required between excitation and angular displacement. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Spectral
open Real Set MeasureTheory Marks
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

open Filter Angles
open scoped MatrixOrder ComplexOrder

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {t E : Ω → ℝ} {d x r c : ℝ}

structure Slice (μ : Measure Ω) (t E : Ω → ℝ) (x r d : ℝ) : Prop where
  pos : 0 < x
  extra : 0 ≤ r
  reaches : Reaches μ t π
  energy : Integrable E μ
  sq : Integrable (fun w => t w^2) μ
  moment : d^2 ≤ ∫ w, t w^2 ∂μ
  above : ∀ᵐ w ∂μ, price x (t w)+r ≤ E w

theorem from_wave {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {q : ℕ} {v : Fin q → F} (h : μ.map t=law v) (ht : Measurable t)
    (hv : ∑ j, ‖v j‖^2=1) (hg : (energyMatrix q - (↑(d^2) : ℂ) • 1).PosSemidef)
    (hr : 0 ≤ r) (ha : ∀ᵐ w ∂μ, allowed x (t w)) (hi : Integrable E μ)
    (hp : ∀ᵐ w ∂μ, price x (t w)+r ≤ E w) : Slice μ t E x r d := by
  have hs := mapped_reaches h ht hv
  exact ⟨radius_pos hs pi_pos ha,hr,hs,hi,angle_integrable h ht,mapped_moment h ht hv hg,hp⟩

theorem Slice.base (s : Slice μ t E x r d) :
    Integrable (fun w => price x (t w)+r) μ ∧
    (∫ w, price x (t w)+r ∂μ)=x+4*(∫ w, t w^2 ∂μ)/x+r := by
  have h : Integrable (fun w => 4*t w^2/x) μ := (s.sq.const_mul _).div_const _
  have hi : Integrable (fun w => x+4*t w^2/x) μ := (integrable_const _).add h
  refine ⟨hi.add (integrable_const _),?_⟩
  unfold price
  rw [integral_add hi (integrable_const _),integral_add (integrable_const _) h,
    integral_div,integral_const_mul,integral_const,integral_const]
  simp [measureReal_def]

theorem Slice.cost (s : Slice μ t E x r d) :
    price x d+r+4*((∫ w, t w^2 ∂μ)-d^2)/x ≤ ∫ w, E w ∂μ := by
  have h := integral_mono_ae s.base.1 s.energy s.above
  rw [s.base.2] at h
  refine le_trans (le_of_eq ?_) h
  unfold price
  ring

theorem Slice.lower (s : Slice μ t E x r d) : price x d+r ≤ ∫ w, E w ∂μ :=
  (le_add_of_nonneg_right (div_nonneg (mul_nonneg (by norm_num)
    (sub_nonneg.mpr s.moment)) s.pos.le)).trans s.cost

omit [IsProbabilityMeasure μ] in
theorem Slice.peak (s : Slice μ t E x r d) (hc : ∀ᵐ w ∂μ, E w ≤ c) :
    4*π ≤ c ∧ (c=4*π → x=2*π ∧ r=0) :=
  support_peak s.reaches pi_pos s.pos s.extra s.above hc

theorem Slice.joint (s : Slice μ t E x r d) (hd : 0 < d) (hc : ∀ᵐ w ∂μ, E w ≤ c) :
    price (opt π c d) d + loss x (opt π c d) + r +
        4*((∫ w, t w^2 ∂μ)-d^2)/x ≤ ∫ w, E w ∂μ := by
  have he := (le_add_of_nonneg_right s.extra).trans (support_price s.reaches s.pos s.above hc)
  exact le_trans (add_le_add (add_le_add (joint_lower s.pos hd he) le_rfl) le_rfl) s.cost

end ModularTime.Gowdy.HistoryReader.Spectral
