import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Tactic.Linarith

/-! # Signed convolution limits at an endpoint -/

noncomputable section
namespace ADM.Slice.Signed
open Filter Finset
open scoped Topology

variable {m j A u x y z : ℕ → ℝ} {c C B S : ℝ}

/-- The orientation-sensitive determinant uses ordinary Cauchy products. -/
def conv (x y : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ range (n+1), x k * y (n-k)

private theorem conv_div (x y j : ℕ → ℝ) (n : ℕ) :
    conv x y n / j n = ∑ k ∈ range (n+1), x k * y (n-k) / j n := by
  simp only [conv, div_eq_mul_inv, sum_mul]

/-- Dominated convergence for triangular sums.  Bounds on the unused part of each
row are unnecessary. -/
theorem triangular_limit {f : ℕ → ℕ → ℝ}
    (hs : HasSum A S) (hu : Summable u)
    (hlim : ∀ k, Tendsto (fun n => f n k) atTop (𝓝 (A k)))
    (hdom : ∀ n k, k ≤ n → |f n k| ≤ u k) :
    Tendsto (fun n => ∑ k ∈ range (n+1), f n k) atTop (𝓝 S) := by
  have hu0 (k : ℕ) : 0 ≤ u k := (abs_nonneg _).trans (hdom k k le_rfl)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε' : 0 < ε / 3 := by positivity
  obtain ⟨N, hNu, hNA⟩ :=
    ((Metric.tendsto_nhds.mp hu.hasSum.tendsto_sum_nat _ hε').and
      (Metric.tendsto_nhds.mp hs.tendsto_sum_nat _ hε')).exists
  have hhead : Tendsto (fun n => ∑ k ∈ range N, f n k) atTop (𝓝 (∑ k ∈ range N, A k)) :=
    tendsto_finset_sum _ (fun k _ => hlim k)
  filter_upwards [eventually_ge_atTop N, Metric.tendsto_nhds.mp hhead _ hε'] with n hn hnf
  have hsub : range N ⊆ range (n+1) := range_mono (hn.trans (Nat.le_succ n))
  have htail : dist (∑ k ∈ range (n+1), f n k) (∑ k ∈ range N, f n k) < ε / 3 := by
    rw [Real.dist_eq, ← sum_sdiff_eq_sub hsub]
    refine lt_of_le_of_lt ((abs_sum_le_sum_abs _ _).trans
      (sum_le_sum (g := u) (fun k hk => hdom n k
        (Nat.le_of_lt_succ (mem_range.mp (mem_sdiff.mp hk).1))))) ?_
    rw [sum_sdiff_eq_sub hsub]
    have hu' := hu.sum_le_tsum (range (n+1)) (fun k _ => hu0 k)
    rw [Real.dist_eq] at hNu
    exact lt_of_le_of_lt (sub_le_sub hu' le_rfl) (abs_sub_lt_iff.mp hNu).2
  exact (dist_triangle _ (∑ k ∈ range N, f n k) _).trans_lt <| lt_of_le_of_lt
    (add_le_add le_rfl (dist_triangle _ (∑ k ∈ range N, A k) _)) (by linarith)

/-- A fixed lag sees the same asymptotic scale.  The global growth bounds
and supermultiplicativity furnish the summable majorant even for large lags. -/
theorem convolution_limit
    (hm : ∀ n, 0 < m n) (hj : ∀ n, 0 < j n)
    (hmul : ∀ i k, m i * m k ≤ m (i+k))
    (hc : 0 < c)
    (hl : ∀ n : ℕ, c * ((n:ℝ)+1) * m n ≤ j n)
    (hh : ∀ n : ℕ, j n ≤ C * ((n:ℝ)+1) * m n)
    (hr : ∀ k : ℕ, Tendsto (fun n => j (n-k) / j n) atTop (𝓝 1))
    (hs : HasSum A S) (hu : Summable u) (hA : ∀ n, |A n| ≤ u n * m n) :
    Tendsto (fun n => conv A j n / j n) atTop (𝓝 S) := by
  have hC : 0 < C := by
    have h := (hj 0).trans_le (hh 0)
    simp only [Nat.cast_zero, zero_add, mul_one] at h
    exact pos_of_mul_pos_left h (hm 0).le
  simp_rw [conv_div]
  apply triangular_limit hs (hu.mul_right (C/c))
  · intro k
    simpa only [← mul_div_assoc, mul_one] using (hr k).const_mul (A k)
  intro n k hk
  have hu0 : 0 ≤ u k := nonneg_of_mul_nonneg_left
    ((abs_nonneg _).trans (hA k)) (hm k)
  have hp := hmul k (n-k)
  rw [Nat.add_sub_of_le hk] at hp
  have hn : (↑(n-k) : ℝ)+1 ≤ (n:ℝ)+1 :=
    add_le_add (Nat.cast_le.mpr (Nat.sub_le n k)) le_rfl
  rw [abs_div, abs_mul, abs_of_pos (hj _), abs_of_pos (hj _),
    ← mul_div_assoc, div_le_div_iff₀ (hj n) hc]
  calc
    _ ≤ u k * m k * (C * (↑(n-k) + 1) * m (n-k)) * c :=
      mul_le_mul_of_nonneg_right (mul_le_mul (hA k) (hh _) (hj _).le
        (mul_nonneg hu0 (hm _).le)) hc.le
    _ = u k * C * (c * (↑(n-k) + 1) * (m k * m (n-k))) := by ring
    _ ≤ u k * C * (c * ((n:ℝ) + 1) * m n) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul_of_nonneg_left hn hc.le) hp
          (mul_nonneg (hm _).le (hm _).le) (by positivity)) (mul_nonneg hu0 hC.le)
    _ ≤ u k * C * j n := mul_le_mul_of_nonneg_left (hl n) (mul_nonneg hu0 hC.le)

/-- The smallness of only one factor is needed. The bound on the other
factor is independent of the summation index. -/
theorem convolution_bound
    (hm : ∀ n, 0 < m n) (hj : ∀ n, 0 < j n)
    (hmul : ∀ i k, m i * m k ≤ m (i+k))
    (hc : 0 < c)
    (hl : ∀ n : ℕ, c * ((n:ℝ)+1) * m n ≤ j n)
    (hx : ∀ n, |x n| ≤ B * m n) (y : ℕ → ℝ) (n : ℕ) :
    |conv x y n / j n| ≤ B / c * (((n:ℝ)+1)⁻¹ *
      ∑ k ∈ range (n+1), |y k| / m k) := by
  have hB : 0 ≤ B := nonneg_of_mul_nonneg_left
    ((abs_nonneg _).trans (hx 0)) (hm 0)
  have hn : 0 < (n:ℝ)+1 := by positivity
  rw [conv_div, ← sum_range_reflect (fun k => |y k| / m k) (n+1),
    Nat.add_sub_cancel, ← mul_assoc, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro k hk
  have hp := hmul k (n-k)
  rw [Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hk))] at hp
  rw [abs_div, abs_mul, abs_of_pos (hj _), div_le_iff₀ (hj n)]
  let v := |y (n-k)| / m (n-k)
  have hv : 0 ≤ v := div_nonneg (abs_nonneg _) (hm _).le
  calc
    _ ≤ B * m k * |y (n-k)| := mul_le_mul_of_nonneg_right (hx _) (abs_nonneg _)
    _ = B * v * (m k * m (n-k)) := by
      dsimp only [v]
      field_simp [(hm (n-k)).ne']
    _ ≤ B * v * m n := mul_le_mul_of_nonneg_left hp (mul_nonneg hB hv)
    _ = B / c * ((n:ℝ)+1)⁻¹ * v * (c * ((n:ℝ)+1) * m n) := by
      field_simp [hc.ne', hn.ne']
    _ ≤ B / c * ((n:ℝ)+1)⁻¹ * v * j n :=
      mul_le_mul_of_nonneg_left (hl n) (by positivity)

/-- A Cesàro estimate sends the mixed convolution to zero. -/
theorem convolution_zero
    (hm : ∀ n, 0 < m n) (hj : ∀ n, 0 < j n)
    (hmul : ∀ i k, m i * m k ≤ m (i+k))
    (hc : 0 < c)
    (hl : ∀ n : ℕ, c * ((n:ℝ)+1) * m n ≤ j n)
    (hx : ∀ n, |x n| ≤ B * m n)
    (hy : Tendsto (fun n => |y n| / m n) atTop (𝓝 0)) :
    Tendsto (fun n => conv x y n / j n) atTop (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero (fun _ => abs_nonneg _) (convolution_bound hm hj hmul hc hl hx y) ?_
  simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, mul_zero] using
    (hy.cesaro.comp (tendsto_add_atTop_nat 1)).const_mul (B/c)

/-- The normalized coefficient residual converges to the signed sum. In
particular, even an error which is little-o of the normalizer gives rigidity. -/
theorem determinant_asymptotic
    (hm : ∀ n, 0 < m n) (hj : ∀ n, 0 < j n)
    (hmul : ∀ i k, m i * m k ≤ m (i+k))
    (hc : 0 < c)
    (hl : ∀ n : ℕ, c * ((n:ℝ)+1) * m n ≤ j n)
    (hh : ∀ n : ℕ, j n ≤ C * ((n:ℝ)+1) * m n)
    (hr : ∀ k : ℕ, Tendsto (fun n => j (n-k) / j n) atTop (𝓝 1))
    (hs : HasSum A S) (hu : Summable u) (hA : ∀ n, |A n| ≤ u n * m n)
    (hx : ∀ n, |x n| ≤ B * m n)
    (hy : Tendsto (fun n => |y n| / m n) atTop (𝓝 0))
    (hz : Tendsto (fun n => |z n| / m n) atTop (𝓝 0)) :
    Tendsto (fun n => (conv A j n - (conv x y n - conv z z n)) / j n) atTop (𝓝 S) := by
  obtain ⟨Bz, hBz⟩ := hz.bddAbove_range
  have hzz (n : ℕ) : |z n| ≤ Bz * m n :=
    (div_le_iff₀ (hm n)).mp (hBz (Set.mem_range_self n))
  have h₁ := convolution_limit hm hj hmul hc hl hh hr hs hu hA
  have h₂ := convolution_zero hm hj hmul hc hl hx hy
  have h₃ := convolution_zero hm hj hmul hc hl hzz hz
  simpa only [sub_div, sub_zero] using h₁.sub (h₂.sub h₃)

/-- A coefficient identity of determinant type forces the signed sum to vanish.
No sign condition is placed on the four input coefficient sequences. -/
theorem determinant_limit
    (hm : ∀ n, 0 < m n) (hj : ∀ n, 0 < j n)
    (hmul : ∀ i k, m i * m k ≤ m (i+k))
    (hc : 0 < c)
    (hl : ∀ n : ℕ, c * ((n:ℝ)+1) * m n ≤ j n)
    (hh : ∀ n : ℕ, j n ≤ C * ((n:ℝ)+1) * m n)
    (hr : ∀ k : ℕ, Tendsto (fun n => j (n-k) / j n) atTop (𝓝 1))
    (hs : HasSum A S) (hu : Summable u) (hA : ∀ n, |A n| ≤ u n * m n)
    (hx : ∀ n, |x n| ≤ B * m n)
    (hy : Tendsto (fun n => |y n| / m n) atTop (𝓝 0))
    (hz : Tendsto (fun n => |z n| / m n) atTop (𝓝 0))
    (he : ∀ n, conv A j n = conv x y n - conv z z n) : S = 0 := by
  have ht := determinant_asymptotic hm hj hmul hc hl hh hr hs hu hA hx hy hz
  exact tendsto_nhds_unique ht (by simpa only [he, sub_self, zero_div] using
    (tendsto_const_nhds (x := (0:ℝ)) (f := (atTop : Filter ℕ))))

#print axioms triangular_limit
#print axioms convolution_limit
#print axioms convolution_bound
#print axioms convolution_zero
#print axioms determinant_asymptotic
#print axioms determinant_limit

end ADM.Slice.Signed
