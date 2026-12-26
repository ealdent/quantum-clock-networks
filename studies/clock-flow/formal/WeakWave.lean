import ClockFlow.Fold

/-! From the exact geometric moments to weak decay at large degree.
Uses the closed span directly, without a regularity assumption on
the ambient Hilbert space or any other part of the spectrum. -/
noncomputable section
namespace ClockFlow.Backward
open Module Submodule Filter Topology
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {T : End ℝ Y} {e : Y} {q : ℝ}

theorem cross (s : T.IsSymmetric)
    (m : ∀ n, inner ℝ e (op T n e) = q^n*‖e‖^2) (j k : ℕ) :
    2*inner ℝ (op T j e) (op T (k+j) e) =
      (q^k+q^(k+2*j))*‖e‖^2 := by
  rw [symmetric _ s,← real_inner_smul_right,pair,inner_add_right,m,m,add_mul]

theorem weak_on_span (s : T.IsSymmetric) (p : 0 < q) (h : q < 1)
    (m : ∀ n, inner ℝ e (op T n e) = q^n*‖e‖^2)
    {x : Y} (l : x ∈ span ℝ (Set.range (fun n => op T n e))) :
    Tendsto (fun n => inner ℝ x (op T n e)) atTop (𝓝 0) := by
  induction l using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨j,rfl⟩ := hv
    apply (tendsto_add_atTop_iff_nat j).mp
    have u := tendsto_pow_atTop_nhds_zero_of_lt_one p.le h
    have a := ((u.add (u.comp (tendsto_add_atTop_nat (2*j)))).mul_const (‖e‖^2)).div_const 2
    simp only [zero_add,zero_mul,zero_div] at a
    apply a.congr'
    filter_upwards with k
    simp only [Function.comp_apply]
    linarith [cross s m j k]
  | zero => simp
  | add u v _ _ hu hv => simpa only [inner_add_left,add_zero] using hu.add hv
  | smul c u _ hu => simpa only [real_inner_smul_left,mul_zero] using hu.const_mul c

theorem weak [CompleteSpace Y] (s : T.IsSymmetric) (p : 0 < q) (h : q < 1)
    (m : ∀ n, inner ℝ e (op T n e) = q^n*‖e‖^2) (bound : ∀ n, ‖op T n e‖ ≤ ‖e‖)
    (x : Y) : Tendsto (fun n => inner ℝ x (op T n e)) atTop (𝓝 0) := by
  let S := span ℝ (Set.range (fun n => op T n e))
  let z := S.topologicalClosure.starProjection x
  have hz : z ∈ closure (S : Set Y) := by
    change z ∈ S.topologicalClosure
    unfold z
    rw [starProjection_apply]
    exact Subtype.property _
  have f (n : ℕ) : inner ℝ x (op T n e) = inner ℝ z (op T n e) := by
    have a : x-z ∈ S.topologicalClosureᗮ := sub_starProjection_mem_orthogonal _
    have b := (S.topologicalClosure.mem_orthogonal' _).mp a (op T n e)
      (S.le_topologicalClosure (subset_span ⟨n,rfl⟩))
    rwa [inner_sub_left,sub_eq_zero] at b
  simp_rw [f]
  rw [Metric.tendsto_atTop]
  intro ε he
  obtain ⟨y,hy,d⟩ := Metric.mem_closure_iff.mp hz (ε/2/(‖e‖+1)) (by positivity)
  obtain ⟨N,a⟩ := Metric.tendsto_atTop.mp (weak_on_span s p h m hy) (ε/2) (by positivity)
  refine ⟨N,fun n hn => ?_⟩
  apply (dist_triangle _ (inner ℝ y (op T n e)) _).trans_lt
  rw [dist_eq_norm,← inner_sub_left,Real.norm_eq_abs]
  rw [dist_eq_norm,lt_div_iff₀ (by positivity)] at d
  have r := (abs_real_inner_le_norm (z-y) (op T n e)).trans
    (mul_le_mul_of_nonneg_left ((bound n).trans (by exact le_add_of_nonneg_right zero_le_one))
      (norm_nonneg _))
  linarith [a n hn]

end ClockFlow.Backward
