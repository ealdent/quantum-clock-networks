import ModularTime.Outliers

/-! Uniform inverse estimate from bounded cost and pointwise tests. -/
namespace ModularTime.Moments
open Set Filter Topology Metric MeasureTheory
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {ν : Measure ℝ} [IsProbabilityMeasure ν]
  {d : E} {G : F} {C ε M b θ : ℝ} {w : ℝ → ℝ}
  {A Q : F →L[ℝ] ℝ} {R : F →L[ℝ] E}
variable {U : E × ℝ → F} {t : E} {W : Set E} {usable : ℝ → ℝ → Prop}

theorem inverse [CompleteSpace E] (k : IsCompact W)
    (u : Continuous U) (size : ∀ z, ‖U z‖ ≤ 1)
    (q : Q G = 0) (n : ∀ z, 0 ≤ Q (U z))
    (far : ∀ s ∈ W, s ≠ t → ∃ D : F →L[ℝ] ℝ, 0 < D G ∧
      ∀ x, Q (U (s,x)) = 0 → D (U (s,x)) = 0)
    (mass : 0 < M) (cost : ∀ x, |x| ≤ w x) (a : 0 < A G) (r : R G = 0)
    (tests : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ s ∈ W, ∀ b θ : ℝ,
      0 < b → b ≤ 1 → 0 ≤ θ → usable b θ →
      ∀ x, test R A Q (s-t) C ε b θ w (fun y => U (s,y)) x) :
    ∃ L : ℝ, 0 < L ∧ ∀ s ∈ W, conclusion U G t w M usable s L := by
  refine Stability.glue k (conclusion U G t w M usable) ?_ ?_
  · intro y _ _ _ _ le h ν inst v i b θ bp bu tp f
    exact (h ν v i b θ bp bu tp f).trans (mul_le_mul_of_nonneg_right le (by positivity))
  intro s hs
  by_cases z : s = t
  · subst s
    let ε := A G/(4*M)
    have e : 0 < ε := by unfold ε; positivity
    have v : ε*M ≤ A G/4 := by unfold ε;exact le_of_eq (by field_simp)
    obtain ⟨C,c,l⟩ := tests ε e
    refine ⟨(‖R‖+‖A‖+C*‖Q‖+A G)/(A G/2),by positivity,?_⟩
    have near := closedBall_mem_nhds t (show 0 < min 1 (A G/4/C) by positivity)
    filter_upwards [mem_nhdsWithin_of_mem_nhds near,self_mem_nhdsWithin] with y f g
    rw [mem_closedBall,dist_eq_norm,le_min_iff,le_div_iff₀' c] at f
    intro ν inst j i b θ bp bu tp h
    exact estimate i j bp bu tp e a r q c (l y g b θ bp bu tp h) f.1 f.2 v
  obtain ⟨D,p,f⟩ := far s hs z
  obtain ⟨L,l,h⟩ := guard (t := t) u size q n s p f mass cost usable
  exact ⟨L,l,h.filter_mono nhdsWithin_le_nhds⟩

end
end ModularTime.Moments
