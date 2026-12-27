import Frontiers.path_capacity.extensions.Count
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Remove one-sided speed conditions from the hypotheses. Ordinary
unit speed at Lebesgue-almost every interior position suffices even
when the signal prior is singular with respect to arclength. -/
namespace PathFlow
open MeasureTheory Set Filter Topology
noncomputable section

theorem left_kernel (t u : ℝ) :
    Tendsto (fun y => after y u) (𝓝[<] t) (𝓝 (before t u)) := by
  by_cases lt : u < t
  · rw [before,if_pos lt]
    have c : Continuous (fun y => Real.cos (y-u)) := by fun_prop
    apply c.continuousWithinAt.tendsto.congr'
    filter_upwards [Ioo_mem_nhdsLT lt] with y hy
    exact (if_pos hy.1.le).symm
  · rw [before,if_neg lt]
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (if_neg (lt_of_lt_of_le hy (le_of_not_gt lt)).not_ge).symm

theorem right_kernel (t u : ℝ) :
    Tendsto (fun y => after y u) (𝓝[>] t) (𝓝 (after t u)) := by
  by_cases le : u ≤ t
  · rw [after,if_pos le]
    have c : Continuous (fun y => Real.cos (y-u)) := by fun_prop
    apply c.continuousWithinAt.tendsto.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (if_pos (le.trans (le_of_lt hy))).symm
  · rw [after,if_neg le]
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT (lt_of_not_ge le)] with y hy
    exact (if_neg hy.2.not_ge).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {μ : Measure ℝ} {h : ℝ → E} {b L : ℝ} {x₀ : E}

theorem velocity_limit (int : Integrable h μ) (t : ℝ) (S : Set ℝ) (k : ℝ → ℝ)
    (lim : ∀ u, Tendsto (fun y => after y u) (𝓝[S] t) (𝓝 (k u))) :
    Tendsto (outgoing μ h x₀ b) (𝓝[S] t)
      (𝓝 ((-Real.sin t) • x₀ - b⁻¹ • ∫ u, k u • h u ∂μ)) := by
  have e : Tendsto (fun y => ∫ u, after y u • h u ∂μ) (𝓝[S] t)
      (𝓝 (∫ u, k u • h u ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun u => ‖h u‖)
    · exact Eventually.of_forall fun y => (int_after int y).aestronglyMeasurable
    · refine Eventually.of_forall fun y => Eventually.of_forall fun u => ?_
      rw [norm_smul, Real.norm_eq_abs]
      apply mul_le_of_le_one_left (norm_nonneg _)
      by_cases a : u ≤ y
      · rw [after,if_pos a]; exact Real.abs_cos_le_one _
      · simp [after,a]
    · exact int.norm
    · exact Eventually.of_forall fun u => (lim u).smul tendsto_const_nhds
  exact ((Real.continuous_sin.continuousWithinAt.tendsto.neg).smul tendsto_const_nhds).sub
    (tendsto_const_nhds.smul e)

def Speed (x : ℝ → E) (L : ℝ) : Prop :=
  ∀ᵐ t ∂volume.restrict (Ioo 0 L), ∃ v : E, HasDerivAt x v t ∧ ‖v‖ = 1

theorem dense_unit (int : Integrable h μ) (speed : Speed (trajectory μ h x₀ b) L)
    {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ L) (lt : s < t) :
    ∃ y ∈ Ioo s t, ‖outgoing μ h x₀ b y‖ = 1 := by
  have nz : volume (Ioo s t) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr lt)).ne'
  obtain ⟨y,hy,v,hv,n⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae nz
    (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo hs ht) le_rfl) speed)
  exact ⟨y,hy, ((uniqueDiffWithinAt_Ioi y).eq_deriv _ (right_deriv int y)
    hv.hasDerivWithinAt) ▸ n⟩

theorem incoming_unit (int : Integrable h μ) (speed : Speed (trajectory μ h x₀ b) L)
    {t : ℝ} (ht : t ∈ Ioc 0 L) : ‖incoming μ h x₀ b t‖ = 1 := by
  have lim : Tendsto (outgoing μ h x₀ b) (𝓝[<] t) (𝓝 (incoming μ h x₀ b t)) :=
    velocity_limit int _ _ _ (left_kernel t)
  by_contra ne
  have e := lim.norm.eventually ((isOpen_ne.mem_nhds ne))
  obtain ⟨s,st,small⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp e
  obtain ⟨y,hy,unit⟩ := dense_unit int speed (le_max_left 0 s) ht.2 (max_lt ht.1 st)
  exact small ⟨lt_of_le_of_lt (le_max_right _ _) hy.1,hy.2⟩ unit

theorem outgoing_unit (int : Integrable h μ) (speed : Speed (trajectory μ h x₀ b) L)
    {t : ℝ} (ht : t ∈ Ico 0 L) : ‖outgoing μ h x₀ b t‖ = 1 := by
  have lim : Tendsto (outgoing μ h x₀ b) (𝓝[>] t) (𝓝 (outgoing μ h x₀ b t)) :=
    velocity_limit int _ _ _ (right_kernel t)
  by_contra ne
  have e := lim.norm.eventually ((isOpen_ne.mem_nhds ne))
  obtain ⟨s,st,small⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp e
  obtain ⟨y,hy,unit⟩ := dense_unit int speed ht.1 (min_le_left L s) (lt_min ht.2 st)
  exact small ⟨hy.1,lt_of_lt_of_le hy.2 (min_le_right _ _)⟩ unit

section Final
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [IsProbabilityMeasure μ] {x : F} {f : ℝ → F}

/-- Continuum version with only the ordinary arclength condition. The
maximality inequalities and integrated equation are premises. The support
is unrestricted except for the compact interval constraint. -/
theorem from_integral (len : 0 < L) (pos : 0 < b)
    (inside : ∀ᵐ t ∂μ, t ∈ Icc 0 L) (cont : ContinuousOn f (Icc 0 L))
    (unit : ∀ t ∈ Icc 0 L, ‖trajectory μ f x b t‖ = 1)
    (speed : Speed (trajectory μ f x b) L) (stop : outgoing μ f x b L = 0)
    (sym : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L,
      inner ℝ (trajectory μ f x b s) (f t) = inner ℝ (trajectory μ f x b t) (f s))
    (linear : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, ∀ a : ℝ,
      trajectory μ f x b s = a • trajectory μ f x b t → f s = a • f t)
    (maximal : ∀ t ∈ Icc 0 L, inner ℝ (trajectory μ f x b t) (f t) ≤ 0)
    (tight : ∀ᵐ t ∂μ, inner ℝ (trajectory μ f x b t) (f t) = 0) :
    ∃ I : Finset ℝ, (I : Set ℝ) = μ.support ∧
      (∫ t, ‖f t‖^2 ∂μ) = 2*((I.card : ℝ)-1)*b^2 / μ.real {0} ∧
      0 < μ.real {0} ∧ μ.real {L} = μ.real {0} ∧
      (∀ t ∈ I, 0 < μ.real {t}) ∧ (∑ t ∈ I, μ.real {t}) = 1 := by
  have int := cont.integrableOn_compact (μ := μ) isCompact_Icc
  unfold IntegrableOn at int
  rw [Measure.restrict_eq_self_of_ae_mem inside] at int
  exact count (x₀ := x) ⟨len,pos,inside,int,cont,unit,fun _ t => incoming_unit int speed t,
    fun _ t => outgoing_unit int speed t,stop,sym,linear,maximal,tight⟩

end Final
end
end PathFlow
