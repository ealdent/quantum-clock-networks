import ModularTime.Average

/-! Uniform recovery from a positive mixture. Each alternative value
of the parameter must miss a detectable part of the original signal
on the zero set of Q. Near the truth a differential test suffices. -/
namespace ModularTime.Stability
open Set Filter Topology Metric MeasureTheory
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {U : E × ℝ → F} {G : F} {t : E} {W : Set E} {K : Set ℝ}
  {A Q : F →L[ℝ] ℝ} {R : F →L[ℝ] E}

def bound (U : E × ℝ → F) (G : F) (t : E) (K : Set ℝ) (s : E) (C : ℝ) :=
  ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], (∀ᵐ x ∂ν, x ∈ K) →
    Integrable (fun x => U (s,x)) ν → ‖s-t‖ ≤ C * ‖(∫ x, U (s,x) ∂ν)-G‖

omit [NormedSpace ℝ E] in
theorem guard (k : IsCompact K) (u : Continuous U)
    (q : Q G = 0) (n : ∀ z, 0 ≤ Q (U z)) (s : E) (a : 0 < A G)
    (lost : ∀ x ∈ K, Q (U (s,x)) = 0 → A (U (s,x)) = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 s, bound U G t K y C := by
  have ca : Continuous (fun z => A (U z)) := A.continuous.comp u
  have cq : Continuous (fun z => Q (U z)) := Q.continuous.comp u
  have e : Continuous (fun x : ℝ => (s,x)) := continuous_const.prodMk continuous_id
  obtain ⟨p,_,l⟩ := ratio (p := fun x => A (U (s,x))-A G/2)
    (q := fun x => Q (U (s,x))) k ((ca.comp e).sub continuous_const) (cq.comp e)
    (fun x _ => n (s,x)) (fun x hx z => by dsimp; rw [lost x hx z]; linarith)
  let D := A - p • Q
  have d : D G = A G := by simp [D,q]
  have h : ∀ᶠ y in 𝓝 s, ∀ x ∈ K, D (U (y,x)) < D G/2 := by
    refine k.eventually_forall_of_forall_eventually (P := fun y x => D (U (y,x)) < D G/2) ?_
    intro x hx
    refine (D.continuous.comp u).continuousAt.eventually (gt_mem_nhds ?_)
    change D (U (s,x)) < D G/2
    rw [d]
    change A (U (s,x)) - p*Q (U (s,x)) < _
    linarith [l x hx]
  have m : 0 < D G := by rwa [d]
  let B := ‖s-t‖+1
  have b : 0 < B := by unfold B;positivity
  have near : ∀ᶠ y in 𝓝 s, ‖y-t‖ < B :=
    ((continuous_id.sub continuous_const).norm.continuousAt).eventually
      (gt_mem_nhds (show ‖s-t‖ < B by unfold B; linarith))
  refine ⟨B*((‖D‖+1)/(D G/2)),by positivity,?_⟩
  filter_upwards [h,near] with y o r
  intro ν inst v i
  have w := separated i m (v.mono (fun x hx => (o x hx).le))
  rw [mul_assoc,div_mul_eq_mul_div]
  refine r.le.trans (le_mul_of_one_le_right b.le ?_)
  rw [le_div_iff₀ (by positivity),one_mul]
  exact w.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

theorem inverse [CompleteSpace E] (k : IsCompact K) (w : IsCompact W) (u : Continuous U)
    (q : Q G = 0) (n : ∀ z, 0 ≤ Q (U z))
    (far : ∀ s ∈ W, s ≠ t → ∃ D : F →L[ℝ] ℝ, 0 < D G ∧
      ∀ x ∈ K, Q (U (s,x)) = 0 → D (U (s,x)) = 0)
    (a : 0 < A G) (r : R G = 0) {C : ℝ} (c : 0 < C)
    (tests : ∀ s ∈ W, ∀ x ∈ K, ‖R (U (s,x))-A (U (s,x)) • (s-t)‖ ≤
      C * (‖s-t‖^2 + Q (U (s,x)))) :
    ∃ L : ℝ, 0 < L ∧ ∀ s ∈ W, bound U G t K s L := by
  refine glue w (bound U G t K) ?_ ?_
  · intro y _ _ _ _ le h ν inst v i
    exact (h ν v i).trans (mul_le_mul_of_nonneg_right le (norm_nonneg _))
  intro s hs
  by_cases z : s = t
  · subst s
    refine ⟨(‖R‖+‖A‖+C*‖Q‖+1)/(A G/2),by positivity,?_⟩
    have near := closedBall_mem_nhds t (show 0 < min 1 (A G/2/C) by positivity)
    filter_upwards [mem_nhdsWithin_of_mem_nhds near,self_mem_nhdsWithin] with y e b
    rw [mem_closedBall,dist_eq_norm,le_min_iff,le_div_iff₀' c] at e
    intro ν inst v i
    exact linear i a r q c (v.mono fun x hx => tests y b x hx) e.1 e.2
  obtain ⟨D,p,f⟩ := far s hs z
  obtain ⟨L,l,h⟩ := guard (t := t) k u q n s p f
  exact ⟨L,l,h.filter_mono nhdsWithin_le_nhds⟩

end
end ModularTime.Stability
