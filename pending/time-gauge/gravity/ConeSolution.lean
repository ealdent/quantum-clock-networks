import ConeSeries

/-! # A global continuous solution of the characteristic integral equation

Both integrations can be passed through the Picard sum on each
characteristic triangle. There is no spatial boundary condition
and no spectral cutoff.
-/
noncomputable section
namespace ADM.Cone
open MeasureTheory Set Filter
open scoped Interval Topology
set_option maxHeartbeats 950000

theorem interval_sum {F : ℕ → ℝ → ℂ} {f : ℝ → ℂ} {d : ℕ → ℝ} {a b : ℝ}
    (hc : ∀ n, Continuous (F n)) (hd : Summable d)
    (hb : ∀ n, ∀ t ∈ [[a,b]], ‖F n t‖ ≤ d n)
    (hs : ∀ t ∈ [[a,b]], HasSum (fun n => F n t) (f t)) :
    HasSum (fun n => ∫ t in a..b, F n t) (∫ t in a..b, f t) :=
  intervalIntegral.hasSum_integral_of_dominated_convergence (fun n _ => d n)
    (fun n => (hc n).aestronglyMeasurable)
    (fun n => Eventually.of_forall fun t ht => hb n t (Ioc_subset_Icc_self ht))
    (Eventually.of_forall fun _ _ => hd) intervalIntegrable_const
    (Eventually.of_forall fun t ht => hs t (Ioc_subset_Icc_self ht))

theorem triangle_sum {F : ℕ → Field} {f : Field} {d : ℕ → ℝ} (x y : ℝ)
    (hc : ∀ n, Continuous (F n)) (hd : Summable d)
    (hb : ∀ n, Bound (min y x) (max y x) (d n) (F n))
    (hs : ∀ p, HasSum (fun n => F n p) (f p)) :
    HasSum (fun n => triangle (F n) (x,y)) (triangle f (x,y)) := by
  refine interval_sum (F := fun n r => ∫ s in y..r, F n (r,s))
    (f := fun r => ∫ s in y..r, f (r,s)) (fun n => inner_cont (hc n) y)
    (hd.mul_right |x-y|) ?_ ?_
  · intro n r hr
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := y) (b := r) (f := fun s => F n (r,s)) (C := d n)
      (fun s hs => hb n r hr s (uIcc_subset_uIcc_left hr (Ioc_subset_Icc_self hs)))
    refine h.trans (mul_le_mul_of_nonneg_left ?_ ((norm_nonneg _).trans
      (hb n r hr y left_mem_uIcc)))
    exact abs_sub_left_of_mem_uIcc hr
  · intro r hr
    exact interval_sum (F := fun n s => F n (r,s)) (f := fun s => f (r,s))
      (fun n => (hc n).comp (continuous_const.prodMk continuous_id)) hd
      (fun n s h => hb n r hr s (uIcc_subset_uIcc_left hr h)) (fun s _ => hs (r,s))

theorem fixed {P D : Field} (hp : Continuous P) (hd : Continuous D) (p : ℝ × ℝ) :
    series P D p = D p - triangle (P * series P D) p := by
  obtain ⟨x,y⟩ := p
  obtain ⟨d,hs,h⟩ := uniform_bound hp hd (min y x) (max y x)
  obtain ⟨M,hM,hm⟩ := bounded hp (min y x) (max y x)
  have e := triangle_sum (F := fun n => P * term P D n) (f := P * series P D)
    x y (fun n => hp.mul (term_cont hp hd n)) (hs.mul_left M)
    (fun n r hr s hS => by
      change ‖P (r,s) * term P D n (r,s)‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul (hm r hr s hS) (h n r hr s hS) (norm_nonneg _) hM)
    (fun q => (summable hp hd q).hasSum.mul_left (P q))
  rw [series, (summable hp hd (x,y)).tsum_eq_zero_add, sub_eq_add_neg,
    ← e.neg.tsum_eq]
  rfl

#print axioms interval_sum
#print axioms triangle_sum
#print axioms fixed
end ADM.Cone
