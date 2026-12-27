import Frontiers.path_capacity.extensions.Evolution

/-! The count from an integrated oscillator and a symmetric force.
There is no boundedness hypothesis on the log operator. We only use
its symmetry and scalar-linearity on the indicated path vectors. -/
namespace PathFlow
open MeasureTheory Set Filter Topology PathContact
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {μ : Measure ℝ} {h : ℝ → E} {b L : ℝ} {x₀ : E}

/-- An integrated candidate. These are analytical assumptions on the
unreduced continuum problem, not conclusions of the counting argument. -/
structure Candidate (μ : Measure ℝ) (h : ℝ → E) (x₀ : E) (b L : ℝ) : Prop where
  length : 0 < L
  positive : 0 < b
  inside : ∀ᵐ t ∂μ, t ∈ Icc 0 L
  integrable : Integrable h μ
  regular : ContinuousOn h (Icc 0 L)
  unit : ∀ t ∈ Icc 0 L, ‖trajectory μ h x₀ b t‖ = 1
  in_unit : ∀ t ∈ Ioc 0 L, ‖incoming μ h x₀ b t‖ = 1
  out_unit : ∀ t ∈ Ico 0 L, ‖outgoing μ h x₀ b t‖ = 1
  terminal : outgoing μ h x₀ b L = 0
  symmetric : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L,
    inner ℝ (trajectory μ h x₀ b s) (h t) = inner ℝ (trajectory μ h x₀ b t) (h s)
  consistent : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, ∀ a : ℝ,
    trajectory μ h x₀ b s = a • trajectory μ h x₀ b t → h s = a • h t
  maximal : ∀ t ∈ Icc 0 L, inner ℝ (trajectory μ h x₀ b t) (h t) ≤ 0
  tight : ∀ᵐ t ∂μ, inner ℝ (trajectory μ h x₀ b t) (h t) = 0

def data (μ : Measure ℝ) (h : ℝ → E) (x₀ : E) (b L : ℝ) : Data E where
  S := μ.support
  L := L
  b := b
  p t := μ.real {t}
  q t := inner ℝ (trajectory μ h x₀ b t) (h t)
  x := trajectory μ h x₀ b
  h := h
  u := incoming μ h x₀ b
  v := outgoing μ h x₀ b

theorem continuous_path (int : Integrable h μ) : Continuous (trajectory μ h x₀ b) := by
  refine continuous_iff_continuousAt.mpr fun t => continuousAt_iff_continuous_left_right.mpr ?_
  exact ⟨continuousWithinAt_Iio_iff_Iic.mp (left_deriv int t).continuousWithinAt,
    continuousWithinAt_Ioi_iff_Ici.mp (right_deriv int t).continuousWithinAt⟩

/-- Symmetry moves the difference quotient off the unbounded operator.
No derivative of h is assumed. -/
theorem quadratic_deriv {x : ℝ → E} {t : ℝ} {S : Set ℝ} {v : E}
    (outside : t ∉ S) (dx : HasDerivWithinAt x v S t) (ch : ContinuousWithinAt h S t)
    (sym : ∀ᶠ y in 𝓝[S] t, inner ℝ (x y) (h t) = inner ℝ (x t) (h y)) :
    HasDerivWithinAt (fun y => inner ℝ (x y) (h y)) (2*inner ℝ v (h t)) S t := by
  rw [hasDerivWithinAt_iff_tendsto_slope' outside] at dx ⊢
  have m : Tendsto (fun y => inner ℝ (slope x t y) (h y + h t)) (𝓝[S] t)
      (𝓝 (inner ℝ v (h t + h t))) := dx.inner (ch.tendsto.add tendsto_const_nhds)
  rw [inner_add_right, ← two_mul] at m
  apply m.congr'
  filter_upwards [sym] with y ey
  rw [slope_def_module, slope_def_module, real_inner_smul_left, inner_add_right,
    inner_sub_left,inner_sub_left,ey,smul_eq_mul]
  ring

theorem range (a : Candidate μ h x₀ b L) : μ.support ⊆ Icc 0 L :=
  Measure.support_subset_of_isClosed isClosed_Icc a.inside

theorem on_support (a : Candidate μ h x₀ b L) (t : ℝ) (ht : t ∈ μ.support) :
    inner ℝ (trajectory μ h x₀ b t) (h t) = 0 := by
  have closed := (ContinuousOn.inner (𝕜 := ℝ) (continuous_path a.integrable
    (x₀ := x₀) (b := b)).continuousOn a.regular).preimage_isClosed_of_isClosed
    isClosed_Icc (isClosed_singleton (x := (0:ℝ)))
  have contain := Measure.support_subset_of_isClosed (μ := μ) closed (a.inside.and a.tight)
  exact (contain ht).2

theorem missing {t : ℝ} (absent : t ∉ μ.support) : μ.real {t} = 0 := by
  have z : μ {t} = 0 :=
    measure_mono_null (singleton_subset_iff.mpr absent) Measure.measure_compl_support
  simp [Measure.real,z]

variable [CompleteSpace E]

theorem origin (a : Candidate μ h x₀ b L) : 0 ∈ μ.support := by
  by_contra absent
  have e := jump (x₀ := x₀) a.integrable a.positive 0
  rw [missing absent, zero_smul, at_zero (a.inside.mono fun _ hu => hu.1), zero_sub,
    smul_neg] at e
  have v := a.out_unit 0 ⟨le_rfl,a.length⟩
  have f := congrArg norm e
  rw [norm_zero, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos a.positive,v,mul_one] at f
  exact a.positive.ne f

theorem endpoint (a : Candidate μ h x₀ b L) : L ∈ μ.support := by
  by_contra absent
  have e := jump (x₀ := x₀) a.integrable a.positive L
  rw [missing absent, zero_smul, a.terminal, sub_zero] at e
  have v := a.in_unit L ⟨a.length,le_rfl⟩
  have f := congrArg norm e
  rw [norm_zero, norm_smul, Real.norm_eq_abs, abs_of_pos a.positive,v,mul_one] at f
  exact a.positive.ne f

end
end PathFlow
