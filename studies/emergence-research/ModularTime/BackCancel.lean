import ModularTime.BackWords

noncomputable section
namespace ModularTime.ReturnTest
open Set Filter Submodule
open scoped InnerProductSpace ComplexConjugate Topology

theorem cancel_line {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace W] [T2Space W] {f : ℝ → V} {g h : ℝ → W} (a : AnalyticLine f)
    (nz : f 0 ≠ 0) (c : Continuous g) (d : Continuous h)
    (eq : ∀ t, f t ≠ 0 → g t = h t) (s : ℝ) : g s = h s := by
  by_contra ne
  have hh : ∀ᶠ t in 𝓝 s, g t ≠ h t := (isOpen_ne_fun c d).mem_nhds ne
  have he : f =ᶠ[𝓝 s] (fun _ => 0) :=
    hh.mono (fun t ht => by by_contra ht'; exact ht (eq t ht'))
  exact nz (congrFun (a.eq_of_eventuallyEq analyticOnNhd_const he) 0)

theorem choose_nonzero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ → V} {g : ℝ → ℝ} (a : AnalyticLine f) (nz : f 0 ≠ 0)
    (c : Continuous g) (one : g 1 ≠ 0) : ∃ t, f t ≠ 0 ∧ g t ≠ 0 := by
  by_contra! h
  exact one (cancel_line a nz c (continuous_const (y:=0)) h 1)

theorem one_sign {f g : ℝ → ℝ} (a : AnalyticLine f) (b : AnalyticLine g)
    (same : f 0 = g 0) (nz : f 0 ≠ 0) (sq : ∀ t, f t ^ 2 = g t ^ 2) : f = g := by
  have h : f 0 ≠ -g 0 := by
    intro e
    exact nz (by linarith)
  have ne : ∀ᶠ t in 𝓝 (0:ℝ), f t ≠ -g t :=
    (isOpen_ne_fun a.continuous b.continuous.neg).mem_nhds h
  exact a.eq_of_eventuallyEq b (ne.mono (fun t ht =>
    (sq_eq_sq_iff_eq_or_eq_neg.mp (sq t)).resolve_right ht))

theorem two_points {g : ℝ → ℝ} (c : Continuous g) (sq : ∀ t, g t ^ 2 = g 0 ^ 2)
    (s : ℝ) : g s = g 0 := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sq s) with h|h
  · exact h
  have hz : (0:ℝ) ∈ range g := by
    rcases le_total (g 0) 0 with h'|h'
    · exact intermediate_value_univ 0 s c ⟨h',by linarith⟩
    · exact intermediate_value_univ s 0 c ⟨by linarith,h'⟩
  obtain ⟨t,ht⟩ := hz
  have hg := sq t
  rw [ht,zero_pow (by decide : 2 ≠ 0)] at hg
  rw [h,sq_eq_zero_iff.mp hg.symm,neg_zero]

theorem conj_line {f : ℝ → ℂ} (a : AnalyticLine f) :
    AnalyticLine (fun t => conj (f t)) :=
  (Complex.conjCLE.toContinuousLinearMap.analyticOnNhd univ).comp a (mapsTo_univ _ _)

end ModularTime.ReturnTest

