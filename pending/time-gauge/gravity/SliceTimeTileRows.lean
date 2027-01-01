import SliceTimeTileLift

/-! # Bounds and adjoints on the two halves of the interval -/
noncomputable section
namespace ADM.Slice.TimeTile
open Filter Set MeasureTheory Pair
open scoped Topology Real InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1300000
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {G V : ℝ → Op E} {a R r t : ℝ}

theorem Regular.selfV (g : Regular G V) (t : ℝ) : IsSelfAdjoint (V t) := by
  have hd := g.deriv t
  have hs := (starL' ℝ (A := Op E)).hasFDerivAt.comp_hasDerivAt t hd
  change HasDerivAt (fun u => star (G u)) (star (V t)) t at hs
  have he (u : ℝ) : star (G u) = G u := g.self u
  simp only [he] at hs
  exact hs.unique hd

theorem row_self (g : Regular G V) (a R u : ℝ) : IsSelfAdjoint (row G V a R u) := by
  unfold row
  split
  · exact g.self a
  · rw [IsSelfAdjoint,star_smul,star_trivial,g.selfV _]

theorem kernel_skew (g : Regular G V) (a R : ℝ) (z : ℝ × ℝ) :
    star (kernel G V a R z) = - kernel G V a R z := by
  rw [kernel,star_sub,star_mul,star_mul,row_self g _ _ z.1,
    row_self g _ _ z.2, neg_sub]

theorem row_meas (g : Regular G V) (a R : ℝ) : StronglyMeasurable (row G V a R) := by
  exact StronglyMeasurable.ite (measurableSet_le measurable_id measurable_const)
    stronglyMeasurable_const (continuous_const.smul
      (g.continuous.comp (show Continuous (fun u : ℝ => a+4*R*u) by fun_prop))).stronglyMeasurable

theorem cut_meas (g : Regular G V) (a R t : ℝ) : StronglyMeasurable (cut G V a R t) :=
  StronglyMeasurable.ite (measurableSet_le measurable_id measurable_const)
    (row_meas g a R) stronglyMeasurable_const

theorem kernel_meas (g : Regular G V) (a R : ℝ) : StronglyMeasurable (kernel G V a R) := by
  have h₁ := (row_meas g a R).comp_measurable (show Measurable (Prod.fst : ℝ × ℝ → ℝ) from measurable_fst)
  have h₂ := (row_meas g a R).comp_measurable (show Measurable (Prod.snd : ℝ × ℝ → ℝ) from measurable_snd)
  exact (h₁.mul h₂).sub (h₂.mul h₁)

/-- On positive arguments the row has an extra factor of `4R`. -/
structure Bounds (G V : ℝ → Op E) (a R M : ℝ) : Prop where
  pos : 0 < M
  cap : ∀ u ∈ Ioc (-1 : ℝ) 1, ‖row G V a R u‖ ≤ M
  scaled : ∀ u ∈ Ioc (0 : ℝ) 1, ‖row G V a R u‖ ≤ 4*R*M

theorem bounds_over (g : Regular G V) (l b : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ a R : ℝ, l ≤ a → 0 < R → a+4*R ≤ b → Bounds G V a R M := by
  have hG : Continuous G := continuous_iff_continuousAt.mpr fun t => (g.deriv t).continuousAt
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := l) (b := b)).exists_bound_of_continuousOn hG.continuousOn
  obtain ⟨D,hD⟩ := (isCompact_Icc (a := l) (b := b)).exists_bound_of_continuousOn
    g.continuous.continuousOn
  let M := |C| + |D| + |b-l| * |D| + 1
  have hM : 0 < M := by unfold M; positivity
  refine ⟨M,hM,?_⟩
  intro a R hl hR hb
  have hp (u : ℝ) (hu : u ∈ Ioc (0:ℝ) 1) : ‖row G V a R u‖ ≤ 4*R*|D| := by
    rw [row,if_neg (not_le.mpr hu.1), norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    refine mul_le_mul_of_nonneg_left ((hD _ ?_).trans (le_abs_self _)) (by positivity)
    exact ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  refine ⟨hM,?_,?_⟩
  · intro u hu
    by_cases hn : u ≤ 0
    · rw [row,if_pos hn]
      refine (hC _ ⟨hl,by linarith⟩).trans ((le_abs_self _).trans ?_)
      unfold M
      linarith [abs_nonneg D, mul_nonneg (abs_nonneg (b-l)) (abs_nonneg D)]
    · refine (hp u ⟨lt_of_not_ge hn,hu.2⟩).trans ?_
      have hk : 4*R ≤ |b-l| := by linarith [le_abs_self (b-l)]
      unfold M
      linarith [abs_nonneg C, abs_nonneg D, mul_le_mul_of_nonneg_right hk (abs_nonneg D)]
  · intro u hu
    refine (hp u hu).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    unfold M
    linarith [abs_nonneg C, mul_nonneg (abs_nonneg (b-l)) (abs_nonneg D)]

theorem bounds_at (g : Regular G V) (a : ℝ) (hR : 0 < R) :
    ∃ M : ℝ, Bounds G V a R M := by
  obtain ⟨M,_,hM⟩ := bounds_over g a (a+4*R)
  exact ⟨M,hM a R le_rfl hR le_rfl⟩

variable {M : ℝ}

omit [CompleteSpace E] in
theorem Bounds.cut_bound (h : Bounds G V a R M) (t : ℝ) :
    ∀ᵐ u ∂μ, ‖cut G V a R t u‖ ≤ M := by
  refine line_mem.mono fun u hu => ?_
  unfold cut
  split
  · exact h.cap u hu
  · simpa only [norm_zero] using h.pos.le

omit [CompleteSpace E] in
theorem Bounds.kernel_bound (h : Bounds G V a R M) (hR : 0 < R) :
    ∀ᵐ z ∂square, ‖kernel G V a R z‖ ≤ 8*R*M^2 := by
  refine square_mem.mono fun z hz => ?_
  by_cases h₁ : z.1 ≤ 0
  · by_cases h₂ : z.2 ≤ 0
    · rw [kernel,row,row,if_pos h₁,if_pos h₂,sub_self,norm_zero]
      positivity
    · have hm := h.scaled z.2 ⟨lt_of_not_ge h₂,hz.2.2⟩
      have hn := h.cap z.1 hz.1
      unfold kernel
      refine (norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
      have hp := h.pos
      calc
        _ ≤ M * (4*R*M) + (4*R*M) * M := by gcongr
        _ = _ := by ring
  · have hm := h.scaled z.1 ⟨lt_of_not_ge h₁,hz.1.2⟩
    have hn := h.cap z.2 hz.2
    unfold kernel
    refine (norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
    have hp := h.pos
    calc
      _ ≤ (4*R*M) * M + M * (4*R*M) := by gcongr
      _ = _ := by ring

#print axioms kernel_skew
#print axioms bounds_over
#print axioms Bounds.kernel_bound
end ADM.Slice.TimeTile
