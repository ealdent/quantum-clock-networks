import Growing
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/- **With infinitely many states a quantity can grow for ever.** The page about growing quantities shows that there is none in a universe with finitely many states. This page gives an example with infinitely many states. The states are the square integrable functions on a line, and the movement shifts them along the line. The question is whether one is on the left half of the line. The chance for a yes never falls, in no state, and it does grow in some states. So a direction that lasts for ever is not against quantum theory as such. It needs infinitely many states. -/
namespace Unending
open scoped InnerProductSpace
open MeasureTheory

/-- The square integrable functions on a line. -/
abbrev Line := Lp ℂ 2 (volume : Measure ℝ)

/-- The movement along the line. -/
noncomputable def go (t : ℝ) (v : Line) : Line := Lp.compMeasurePreserving (fun x => x + t) (measurePreserving_add_right volume t) v

theorem go_apply (t : ℝ) (v : Line) : go t v =ᵐ[volume] fun x => v (x + t) := Lp.coeFn_compMeasurePreserving v (measurePreserving_add_right volume t)

/-- What is left of a state on the left half of the line. -/
noncomputable def cut (v : Line) : Line := ((Lp.memLp v).indicator (measurableSet_Iic (a := (0 : ℝ)))).toLp _

theorem cut_apply (v : Line) : cut v =ᵐ[volume] Set.indicator (Set.Iic 0) v := MemLp.coeFn_toLp _

/-- The question whether one is on the left half of the line. -/
noncomputable def ask : Line →L[ℂ] Line := LinearMap.mkContinuous
  { toFun := cut
    map_add' := fun v w => by
      refine Lp.ext ?_
      filter_upwards [cut_apply (v + w), cut_apply v, cut_apply w, Lp.coeFn_add v w, Lp.coeFn_add (cut v) (cut w)] with x h1 h2 h3 h4 h5
      rw [h1, h5, Pi.add_apply, h2, h3]
      by_cases hx : x ∈ Set.Iic (0 : ℝ)
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Set.indicator_of_mem hx, h4, Pi.add_apply]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, add_zero]
    map_smul' := fun c v => by
      refine Lp.ext ?_
      filter_upwards [cut_apply (c • v), cut_apply v, Lp.coeFn_smul c v, Lp.coeFn_smul c (cut v)] with x h1 h2 h3 h4
      rw [RingHom.id_apply, h1, h4, Pi.smul_apply, h2]
      by_cases hx : x ∈ Set.Iic (0 : ℝ)
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, h3, Pi.smul_apply]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, smul_zero] } 1 fun v => by
    rw [one_mul]
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [cut_apply v] with x h
    change ‖cut v x‖ ≤ _
    rw [h]
    exact norm_indicator_le_norm_self _ _

theorem ask_apply (v : Line) : ask v =ᵐ[volume] Set.indicator (Set.Iic 0) v := cut_apply v

/-- At the time `t` the chance is the part of the state to the left of `t`. -/
theorem shown (t : ℝ) (v : Line) : Growing.shows ask (go t v) = ∫ x in Set.Iic t, ‖v x‖ ^ 2 := by
  have e : (fun x => ⟪go t v x, ask (go t v) x⟫_ℂ) =ᵐ[volume] fun x => ((Set.indicator (Set.Iic 0) (fun x => ‖v (x + t)‖ ^ 2) x : ℝ) : ℂ) := by
    filter_upwards [ask_apply (go t v), go_apply t v] with x h1 h2
    rw [h1]
    by_cases hx : x ∈ Set.Iic (0 : ℝ)
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, h2, inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, inner_zero_right, Complex.ofReal_zero]
  rw [Growing.shows, L2.inner_def, integral_congr_ae e, integral_complex_ofReal, Complex.ofReal_re, integral_indicator measurableSet_Iic]
  have p := (measurePreserving_add_right volume t).setIntegral_preimage_emb (measurableEmbedding_addRight t) (fun x => ‖v x‖ ^ 2) (Set.Iic t)
  rw [← p]
  congr 2
  ext x
  simp

theorem fine (v : Line) : Integrable (fun x => ‖v x‖ ^ 2) volume := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)

/-- **Here a quantity always grows.** In no state the chance ever falls. -/
theorem grows : Growing.Grows go ask := fun s t h v => by
  rw [shown, shown]
  exact setIntegral_mono_set (fine v).integrableOn (Filter.Eventually.of_forall fun x => sq_nonneg _) (Set.Iic_subset_Iic.mpr h).eventuallyLE

/-- **And it does grow.** There is a state in which the chance is zero at the time `0` and one at the time `1`. -/
theorem really : ∃ v : Line, Growing.shows ask (go 0 v) = 0 ∧ Growing.shows ask (go 1 v) = 1 := by
  have fin : volume (Set.Ioc (0 : ℝ) 1) ≠ ⊤ := by simp
  set v : Line := indicatorConstLp 2 measurableSet_Ioc fin 1 with hv
  have e : ∀ t : ℝ, ∫ x in Set.Iic t, ‖v x‖ ^ 2 = ∫ x in Set.Iic t, Set.indicator (Set.Ioc (0 : ℝ) 1) (fun _ => (1 : ℝ)) x := fun t => by
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Ioc) (hμs := fin) (c := (1 : ℂ))] with x h
    rw [hv, h]
    by_cases hx : x ∈ Set.Ioc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]; simp
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]; simp
  refine ⟨v, ?_, ?_⟩
  · rw [shown, e, setIntegral_indicator measurableSet_Ioc, show Set.Iic (0 : ℝ) ∩ Set.Ioc 0 1 = ∅ by ext x; simp; intro a b; linarith]
    simp
  · rw [shown, e, setIntegral_indicator measurableSet_Ioc, show Set.Iic (1 : ℝ) ∩ Set.Ioc 0 1 = Set.Ioc 0 1 by ext x; simp]
    simp

#print axioms go_apply
#print axioms cut_apply
#print axioms ask_apply
#print axioms shown
#print axioms fine
#print axioms grows
#print axioms really
end Unending
