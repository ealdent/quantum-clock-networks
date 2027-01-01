import SliceEndpointSeriesRoot

/-! # Absolutely convergent scalar products for two separated positive roots -/
noncomputable section
namespace ADM.Slice.Endpoint
open Filter Set
open scoped Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

namespace Series
variable {a b t : ℝ}

theorem factors (hb : 0 < b) (ha : b < a) (ht : |t| * a < 1) :
    |a*t| < 1 ∧ |b*t| < 1 := by
  have hp := hb.trans ha
  rw [abs_mul,abs_mul,abs_of_pos hp,abs_of_pos hb,mul_comm a,mul_comm b]
  exact ⟨ht,lt_of_le_of_lt (mul_le_mul_of_nonneg_left ha.le (abs_nonneg t)) ht⟩

theorem q_pos (hb : 0 < b) (ha : b < a) (ht : |t| * a < 1) : 0 < q a b t := by
  obtain ⟨h₁,h₂⟩ := factors hb ha ht
  exact mul_pos (sub_pos.mpr (lt_of_le_of_lt (le_abs_self _) h₁))
    (sub_pos.mpr (lt_of_le_of_lt (le_abs_self _) h₂))

theorem convolution {x y : ℝ} {F G : ℕ → ℝ} (C : ℝ)
    (hf : HasSum (fun n : ℕ => F n * t^n) x)
    (hg : HasSum (fun n : ℕ => G n * t^n) y) :
    HasSum (fun n : ℕ => C * (∑ k ∈ Finset.range (n+1), F k * G (n-k)) * t^n)
      (C * (x*y)) := by
  have he := (hasSum_sum_range_mul_of_summable_norm hf.summable.norm hg.summable.norm).mul_left C
  rw [hf.tsum_eq,hg.tsum_eq] at he
  convert he using 1
  funext n
  rw [mul_assoc,Finset.sum_mul]
  apply congrArg (C * ·)
  refine Finset.sum_congr rfl fun k hk => ?_
  have he : t^n = t^k * t^(n-k) := by
    rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
  rw [he]
  ring

theorem scaled_root (ht : |a*t| < 1) :
    HasSum (fun n : ℕ => (c n * a^n) * t^n) (1 / (Real.sqrt (1-a*t))^3) := by
  simpa only [mul_pow,← mul_assoc] using root_sum ht

theorem scaled_geom (ht : |a*t| < 1) :
    HasSum (fun n : ℕ => a^n * t^n) (1-a*t)⁻¹ := by
  simpa only [mul_pow] using hasSum_geometric_of_norm_lt_one (by rwa [Real.norm_eq_abs] :
    ‖a*t‖ < 1)

end Series

theorem g_sum {a b t : ℝ} (hb : 0 < b) (ha : b < a) (ht : |t| * a < 1) :
    HasSum (fun n => g a b n * t^n) (halfSq a b / (Real.sqrt (q a b t))^3) := by
  obtain ⟨h₁,h₂⟩ := Series.factors hb ha ht
  have he := Series.convolution (halfSq a b) (Series.scaled_root h₁) (Series.scaled_root h₂)
  convert he using 1
  · funext n
    unfold g
    refine congrArg (· * t^n) (congrArg (halfSq a b * ·) (Finset.sum_congr rfl ?_))
    intro k _
    ring
  · rw [q,Real.sqrt_mul (sub_nonneg.mpr ((le_abs_self _).trans h₁.le)),mul_pow]
    simp only [div_eq_mul_inv,mul_inv,one_mul]

theorem w_sum {a b t : ℝ} (hb : 0 < b) (ha : b < a) (ht : |t| * a < 1) :
    HasSum (fun n => w a b n * t^n) (halfSq a b / q a b t) := by
  obtain ⟨h₁,h₂⟩ := Series.factors hb ha ht
  rw [q,div_eq_mul_inv,mul_inv]
  exact Series.convolution (halfSq a b) (Series.scaled_geom h₁) (Series.scaled_geom h₂)

#print axioms g_sum
#print axioms w_sum
end ADM.Slice.Endpoint
