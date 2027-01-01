import ModularTime.AreaClockTruncate

/-! A bounded test of the conditional occupation K at resolution Y.
The laws may vary with the number of preparations and the clock reading.
No integrability assumption on K itself is needed. -/
noncomputable section
namespace ModularTime.Gowdy.Diagnostic
open MeasureTheory Set Filter Real Topology
set_option maxHeartbeats 1200000

def clipped (Y k : ℝ) : ℝ := min 1 (max 0 k / Y)

theorem clip_mem {Y : ℝ} (hy : 0 < Y) (k : ℝ) : clipped Y k ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (div_nonneg (le_max_left _ _) hy.le),min_le_left _ _⟩

theorem clip_int {Y : ℝ} (hy : 0 < Y) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Integrable (clipped Y) μ := by
  apply (integrable_const (1:ℝ)).mono'
  · exact (show Continuous (clipped Y) by unfold clipped; fun_prop).aestronglyMeasurable
  · filter_upwards with k
    simpa only [Real.norm_eq_abs,abs_of_nonneg (clip_mem hy k).1] using (clip_mem hy k).2

/-- Keep even negative spectral values in the ambient space, with cost zero. -/
theorem probability_bounds {Y ε : ℝ} (hy : 0 < Y) (he : 0 < ε)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    min 1 ε * μ.real (Ici (ε*Y)) ≤ ∫ k, clipped Y k ∂μ ∧
    (∫ k, clipped Y k ∂μ) ≤ ε + μ.real (Ici (ε*Y)) := by
  let A := Ici (ε*Y)
  have ha : MeasurableSet A := measurableSet_Ici
  have hw : Integrable (A.indicator (fun _ => min 1 ε)) μ :=
    (integrable_const _).indicator ha
  have hv : Integrable (A.indicator (fun _ => (1:ℝ))) μ :=
    (integrable_const _).indicator ha
  constructor
  · apply le_trans _ (integral_mono hw (clip_int hy μ) ?_)
    · rw [integral_indicator_const _ ha,smul_eq_mul,mul_comm]
    intro k
    by_cases hk : k ∈ A
    · rw [indicator_of_mem hk]
      exact min_le_min le_rfl ((le_div_iff₀ hy).mpr (le_trans (show ε*Y ≤ k from hk)
        (le_max_right _ _)))
    rw [indicator_of_notMem hk]
    exact (clip_mem hy k).1
  · apply le_trans (integral_mono (clip_int hy μ) ((integrable_const ε).add hv) ?_)
    · simp only [Pi.add_apply]
      rw [integral_add (integrable_const ε) hv,integral_const,integral_indicator_const _ ha]
      simp [A]
    intro k
    simp only [Pi.add_apply]
    by_cases hk : k ∈ A
    · rw [indicator_of_mem hk]
      exact (clip_mem hy k).2.trans (le_add_of_nonneg_left he.le)
    rw [indicator_of_notMem hk,add_zero]
    exact (min_le_right _ _).trans ((div_le_iff₀ hy).mpr (max_le (by positivity)
      (le_of_not_ge (show ¬ ε*Y ≤ k from hk))))

structure Family where
  laws : Set (Measure ℝ)
  populated : laws.Nonempty
  prob : ∀ μ ∈ laws, IsProbabilityMeasure μ

def worst (F : Family) (h : Measure ℝ → ℝ) := sSup (h '' F.laws)
def test (F : Family) (Y : ℝ) := worst F (fun μ => ∫ k, clipped Y k ∂μ)
def tail (F : Family) (Y ε : ℝ) := worst F (fun μ => μ.real (Ici (ε*Y)))

theorem worst_bounds (F : Family) (h : Measure ℝ → ℝ)
    (hb : ∀ μ ∈ F.laws, h μ ∈ Icc (0:ℝ) 1) :
    worst F h ∈ Icc (0:ℝ) 1 ∧ (∀ μ ∈ F.laws, h μ ≤ worst F h) := by
  have hu : ∀ x ∈ h '' F.laws, x ≤ 1 := by
    rintro _ ⟨μ,hμ,rfl⟩
    exact (hb μ hμ).2
  have hl (μ) (hμ : μ ∈ F.laws) : h μ ≤ worst F h :=
    le_csSup (show BddAbove (h '' F.laws) from ⟨1,hu⟩) (mem_image_of_mem h hμ)
  obtain ⟨μ,hμ⟩ := F.populated
  exact ⟨⟨(hb μ hμ).1.trans (hl μ hμ),csSup_le (F.populated.image h) hu⟩,hl⟩

theorem uniform (F : Family) {Y ε : ℝ} (hy : 0 < Y) (he : 0 < ε) :
    0 ≤ test F Y ∧ 0 ≤ tail F Y ε ∧
    min 1 ε * tail F Y ε ≤ test F Y ∧ test F Y ≤ ε + tail F Y ε := by
  have hm := worst_bounds F (fun μ => ∫ k, clipped Y k ∂μ) (by
    intro μ hμ
    letI := F.prob μ hμ
    exact ⟨integral_nonneg (fun k => (clip_mem hy k).1),
      (integral_mono (clip_int hy μ) (integrable_const (1:ℝ))
        (fun k => (clip_mem hy k).2)).trans_eq (by simp)⟩)
  have ht := worst_bounds F (fun μ => μ.real (Ici (ε*Y))) (by
    intro μ hμ
    letI := F.prob μ hμ
    exact ⟨measureReal_nonneg,(measureReal_mono (subset_univ _)).trans (by simp)⟩)
  refine ⟨hm.1.1,ht.1.1,?_,?_⟩
  · rw [mul_comm,← le_div_iff₀ (lt_min zero_lt_one he)]
    refine csSup_le (F.populated.image _) ?_
    rintro _ ⟨μ,hμ,rfl⟩
    letI := F.prob μ hμ
    rw [le_div_iff₀ (lt_min zero_lt_one he),mul_comm]
    exact (probability_bounds hy he μ).1.trans (hm.2 μ hμ)
  · refine csSup_le (F.populated.image _) ?_
    rintro _ ⟨μ,hμ,rfl⟩
    letI := F.prob μ hμ
    exact (probability_bounds hy he μ).2.trans (add_le_add_left (ht.2 μ hμ) _)

theorem test_iff (F : ℕ → Family) (Y : ℕ → ℝ) (hy : ∀ n, 0 < Y n) :
    Tendsto (fun n => test (F n) (Y n)) atTop (𝓝 0) ↔
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => tail (F n) (Y n) ε) atTop (𝓝 0) := by
  constructor
  · intro h ε he
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun n => test (F n) (Y n)/min 1 ε) atTop (𝓝 0) by
        simpa using h.div_const (min 1 ε)) (fun n => (uniform (F n) (hy n) he).2.1)
    intro n
    rw [le_div_iff₀ (lt_min zero_lt_one he),mul_comm]
    exact (uniform (F n) (hy n) he).2.2.1
  intro h
  apply tendsto_order.mpr
  constructor
  · intro x hx
    exact Eventually.of_forall (fun n => hx.trans_le (uniform (F n) (hy n) zero_lt_one).1)
  intro x hx
  have h' := half_pos hx
  filter_upwards [((tendsto_order.mp (h _ h')).2 _ h')] with n hn
  exact (uniform (F n) (hy n) h').2.2.2.trans_lt (by linarith)

end ModularTime.Gowdy.Diagnostic
