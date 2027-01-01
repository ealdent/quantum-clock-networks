import Kasner
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/- A function that repeats, and that has no part along any of the pure tones of its period, is zero. -/
namespace Tunes
open MeasureTheory Filter
open scoped Topology ComplexConjugate

variable {T : ℝ} [T0 : Fact (0 < T)]

/-- The first tone. -/
noncomputable def tone : C(AddCircle T, ℂ) := ⟨fun x => (AddCircle.toCircle x : ℂ), continuous_subtype_val.comp AddCircle.continuous_toCircle⟩

omit T0 in
theorem tone_at (s : ℝ) (n : ℤ) : (tone (T := T) (s : AddCircle T)) ^ n = Complex.exp (2 * Real.pi * n * s / T * Complex.I) := by
  show (AddCircle.toCircle (s : AddCircle T) : ℂ) ^ n = _
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, ← Complex.exp_int_mul]
  congr 1; push_cast; ring

theorem silent {f : ℝ → ℂ} (cf : Continuous f) (per : Function.Periodic f T) (no : ∀ n : ℤ, ∫ s in (0 : ℝ)..T, Complex.exp (2 * Real.pi * n * s / T * Complex.I) * f s = 0) (s : ℝ) : f s = 0 := by
  have T1 := T0.out
  let F : C(AddCircle T, ℂ) := ⟨per.lift, continuous_coinduced_dom.mpr cf⟩
  have Fs : ∀ s : ℝ, F (s : AddCircle T) = f s := fun s => per.lift_coe s
  let A : StarSubalgebra ℂ C(AddCircle T, ℂ) := StarAlgebra.adjoin ℂ {tone}
  have full : A.topologicalClosure = ⊤ := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A fun x y ne => ⟨_, ⟨tone, StarAlgebra.self_mem_adjoin_singleton ℂ _, rfl⟩, fun h => ne (AddCircle.injective_toCircle T1.ne' (Subtype.ext h))⟩
  have pure : ∀ g ∈ Submonoid.closure ({tone} ∪ star {tone} : Set C(AddCircle T, ℂ)), ∃ n : ℤ, ∀ x, g x = tone x ^ n := fun g hg => by
    have t0 : ∀ x : AddCircle T, tone x ≠ 0 := fun x => Circle.coe_ne_zero _
    induction hg using Submonoid.closure_induction with
    | mem g h =>
      rcases h with h | h
      · exact ⟨1, fun x => by rw [show g = tone from h, zpow_one]⟩
      · refine ⟨-1, fun x => ?_⟩
        have e : g = star tone := by rw [← star_star g]; exact congrArg star (show star g = tone from h)
        rw [e, zpow_neg_one]
        exact (Circle.coe_inv_eq_conj _).symm
    | one => exact ⟨0, fun x => by rw [zpow_zero]; rfl⟩
    | mul g h _ _ a b =>
      obtain ⟨n, hn⟩ := a
      obtain ⟨m, hm⟩ := b
      exact ⟨n + m, fun x => by rw [ContinuousMap.mul_apply, hn, hm, zpow_add₀ (t0 x)]⟩
  have co : ∀ g : C(AddCircle T, ℂ), Continuous fun s : ℝ => g (s : AddCircle T) * f s := fun g => (g.continuous.comp (AddCircle.continuous_mk' T)).mul cf
  have span : ∀ g ∈ Submodule.span ℂ (Submonoid.closure ({tone} ∪ star {tone} : Set C(AddCircle T, ℂ)) : Set C(AddCircle T, ℂ)), ∫ s in (0 : ℝ)..T, g (s : AddCircle T) * f s = 0 := fun g hg => by
    induction hg using Submodule.span_induction with
    | mem g h =>
      obtain ⟨n, hn⟩ := pure g h
      rw [← no n]
      exact intervalIntegral.integral_congr fun s _ => by show g _ * f s = _; rw [hn, tone_at]
    | zero => simp
    | add g h _ _ a b =>
      have := intervalIntegral.integral_add ((co g).intervalIntegrable (μ := volume) 0 T) ((co h).intervalIntegrable 0 T)
      rw [a, b, add_zero] at this
      rw [← this]
      exact intervalIntegral.integral_congr fun s _ => add_mul _ _ _
    | smul z g _ a =>
      have := intervalIntegral.integral_const_mul (μ := volume) (a := 0) (b := T) z fun s : ℝ => g (s : AddCircle T) * f s
      rw [a, mul_zero] at this
      rw [← this]
      exact intervalIntegral.integral_congr fun s _ => mul_assoc _ _ _
  have none : ∀ g ∈ A, ∫ s in (0 : ℝ)..T, g (s : AddCircle T) * f s = 0 := fun g hg => span g (by
    rw [← Algebra.adjoin_eq_span, ← StarAlgebra.adjoin_toSubalgebra]; exact hg)
  -- The function itself, turned around, is nearly a sum of tones.
  have sq : ∫ s in (0 : ℝ)..T, (‖f s‖ ^ 2 : ℝ) = 0 := by
    let N := ∫ s in (0 : ℝ)..T, ‖f s‖
    have N0 : 0 ≤ N := intervalIntegral.integral_nonneg T1.le fun s _ => norm_nonneg _
    refine le_antisymm (le_of_forall_pos_le_add fun ε e => ?_) (intervalIntegral.integral_nonneg T1.le fun s _ => sq_nonneg _)
    have mem : star F ∈ closure (A : Set C(AddCircle T, ℂ)) := by
      have : star F ∈ A.topologicalClosure := by rw [full]; exact StarSubalgebra.mem_top
      exact this
    obtain ⟨g, hg, d⟩ := Metric.mem_closure_iff.mp mem (ε / (N + 1)) (by positivity)
    have e1 : ((∫ s in (0 : ℝ)..T, (‖f s‖ ^ 2 : ℝ) : ℝ) : ℂ) = ∫ s in (0 : ℝ)..T, (star F - g) (s : AddCircle T) * f s := by
      have := intervalIntegral.integral_sub ((co (star F)).intervalIntegrable (μ := volume) 0 T) ((co g).intervalIntegrable 0 T)
      rw [none g hg, sub_zero] at this
      rw [← intervalIntegral.integral_ofReal]
      refine Eq.trans ?_ (this.symm.trans (intervalIntegral.integral_congr fun s _ => (sub_mul _ _ _).symm))
      refine intervalIntegral.integral_congr fun s _ => ?_
      show ((‖f s‖ ^ 2 : ℝ) : ℂ) = conj (F s) * f s
      rw [Fs, Complex.conj_mul', Complex.ofReal_pow]
    have b : ‖∫ s in (0 : ℝ)..T, (star F - g) (s : AddCircle T) * f s‖ ≤ ∫ s in (0 : ℝ)..T, ε / (N + 1) * ‖f s‖ :=
      intervalIntegral.norm_integral_le_of_norm_le T1.le (Eventually.of_forall fun s _ => by
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_right ((ContinuousMap.norm_coe_le_norm _ _).trans ?_) (norm_nonneg _)
        rw [← dist_eq_norm]; exact d.le) ((by fun_prop : Continuous fun s => ε / (N + 1) * ‖f s‖).intervalIntegrable _ _)
    rw [← e1, Complex.norm_real, intervalIntegral.integral_const_mul] at b
    refine (le_abs_self _).trans (b.trans ?_)
    rw [zero_add, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    show ε * N ≤ ε * (N + 1)
    nlinarith
  obtain ⟨s', hs', e⟩ := per.exists_mem_Ico₀ T1 s
  rw [e]
  by_contra h
  have := intervalIntegral.integral_pos T1 (f := fun s => ‖f s‖ ^ 2) (by fun_prop) (fun s _ => sq_nonneg _) ⟨s', ⟨hs'.1, hs'.2.le⟩, by positivity⟩
  exact this.ne' sq

#print axioms silent
end Tunes
