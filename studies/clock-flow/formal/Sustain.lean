import ClockFlow.TailMeasure

/-! Performance is defined by arbitrarily long runs, with one
and the same device throughout. Occasional high values are allowed. -/
noncomputable section
namespace ClockFlow.Sustained
open Real Filter Topology Finset
variable {f g u : ℕ → ℝ} {x y b c : ℝ}

def reaches (f : ℕ → ℝ) (b : ℝ) := ∀ l < b, ∃ᶠ n in atTop, l < avg f n

theorem reaches_of_tendsto (h : Tendsto f atTop (𝓝 b)) : reaches f b :=
  fun _ l => ((avg_limit h).eventually (lt_mem_nhds l)).frequently

theorem avg_shift (k : ℕ) (w : ∀ n, |f n| ≤ c) :
    Tendsto (fun n => avg (fun i => f (i+k)) n - avg f n) atTop (𝓝 0) := by
  let r := fun n => (∑ i ∈ range k, f (n+i)) - ∑ i ∈ range k, f i
  have t (n : ℕ) : |r n| ≤ k*c+k*c := by
    apply (abs_sub _ _).trans
    have b (a : ℕ → ℝ) (h : ∀ i, |a i| ≤ c) : |∑ i ∈ range k, a i| ≤ k*c := by
      apply (abs_sum_le_sum_abs _ _).trans
      simpa using sum_le_sum (s := range k) fun i _ => h i
    exact add_le_add (b _ fun i => w (n+i)) (b _ w)
  apply (bounded_over t).congr'
  filter_upwards with n
  rw [avg,avg,← sub_div]
  unfold r
  congr 1
  have z := sum_range_add f k n
  have e := sum_range_add f n k
  rw [Nat.add_comm] at z
  simp_rw [Nat.add_comm k] at z
  linarith

theorem avg_weight (k : ℕ) (w : ∀ n, |f n| ≤ c) (t : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun n => avg (fun i => u i*f (i+k)) n - x*avg f n) atTop (𝓝 0) := by
  have a : Tendsto (fun i => (u i-x)*f (i+k)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun i => |u i-x| * c)
    · intro i
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul_of_nonneg_left (w _) (abs_nonneg _)
    simpa using (t.sub_const x).abs.mul_const c
  have b := (avg_zero a).add ((avg_shift k w).const_mul x)
  simp only [sub_mul,avg_sub,avg_scale,mul_zero,zero_add] at b
  apply b.congr'
  filter_upwards with i
  ring

theorem reaches.bound (p : reaches f b) (k : ℕ) (w : ∀ n, |f n| ≤ c)
    (t : Tendsto u atTop (𝓝 x)) (q : 0 ≤ x)
    (r : Tendsto (avg g) atTop (𝓝 y)) (d : ∀ n, u n*f (n+k) ≤ g n) : x*b ≤ y := by
  let h := fun n => avg g n-(avg (fun i => u i*f (i+k)) n-x*avg f n)
  have e : Tendsto h atTop (𝓝 y) := by simpa [h] using r.sub (avg_weight k w t)
  have z (n : ℕ) : x*avg f n ≤ h n := by
    unfold h
    linarith [avg_mono d n]
  by_contra! a
  have j : ∃ l < b, y < x*l := by
    rcases q.eq_or_lt with v|v
    · exact ⟨b-1,by linarith,by simpa [← v] using a⟩
    obtain ⟨l,g,k⟩ := exists_between ((div_lt_iff₀' v).mpr a)
    exact ⟨l,k,(div_lt_iff₀' v).mp g⟩
  obtain ⟨l,lo,hi⟩ := j
  obtain ⟨n,nl,nh⟩ := ((p l lo).and_eventually (e.eventually (gt_mem_nhds hi))).exists
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left nl.le q).trans (z n))) nh

end ClockFlow.Sustained
