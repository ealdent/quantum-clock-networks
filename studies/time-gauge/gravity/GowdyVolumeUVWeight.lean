import GowdyVolumeUVCuspBase
import GowdyVolumeUVCuspMesh

/-! # Carrier-weighted short-time survival bound

The slow and fast bounds on each amplitude combine before squaring.
A telescoping majorant then sums all modes, including for arbitrarily
small nonzero carriers and for a zero time step.
-/

noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter
open scoped Topology
set_option maxHeartbeats 650000

private theorem sum_weight {f : ℕ → ℝ} {a b D : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hD : 0 ≤ D)
    (hn : ∀ n, 0 ≤ f n) (hs : Summable f)
    (hw : ∀ n : ℕ, f n * (a + ((n:ℝ)+1)*b)^2 ≤ D * a^2 * b^2) :
    (∑' n, f n) ≤ D * (a*b) := by
  let F (n : ℕ) := D*a^2*b / (a+(n:ℝ)*b)
  have h (n : ℕ) : f n ≤ F n - F (n+1) := by
    have h₁ : 0 < a + (n:ℝ)*b := by positivity
    have h₂ : 0 < a + ((n:ℝ)+1)*b := by positivity
    have he : F n - F (n+1) =
        D*a^2*b^2 / ((a+(n:ℝ)*b) * (a+((n:ℝ)+1)*b)) := by
      unfold F
      rw [Nat.cast_add,Nat.cast_one]
      field_simp
      ring
    rw [he,le_div_iff₀ (mul_pos h₁ h₂)]
    refine (mul_le_mul_of_nonneg_left ?_ (hn n)).trans (hw n)
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by linarith only [hb]) h₂.le
  refine le_of_tendsto hs.hasSum.tendsto_sum_nat (Eventually.of_forall fun N => ?_)
  calc
    _ ≤ ∑ n ∈ Finset.range N, (F n - F (n+1)) := Finset.sum_le_sum fun n _ => h n
    _ = F 0 - F N := Finset.sum_range_sub' F N
    _ ≤ F 0 := sub_le_self _ (by unfold F; positivity)
    _ = _ := by
      simp only [F,Nat.cast_zero,zero_mul,add_zero]
      field_simp

/-- The total yield is controlled by the first power of the carrier,
with one constant for all nonzero carriers. -/
theorem yield_weight {k h : ℝ} (hk : k ≠ 0) (hh : |h| ≤ 1) :
    (∑' n, yieldAt (freqScale k) h n) ≤
      (Real.exp 2 + Phase.firstBound 1 / (8*Real.pi))^2 * (|k| * |h|) := by
  refine sum_weight (abs_pos.mpr hk) (abs_nonneg h) (sq_nonneg _)
    (yield_nonneg _ _) (yield_summable (freq_ne hk) hh) ?_
  intro n
  let p := solve (freqScale k * ((n:ℝ)+1)) 0
  have low : ‖p.v h‖ ≤ Real.exp 2 * |h| := by
    simpa only [sub_zero] using p.short_v (by norm_num) hh
  have high : ‖p.v h‖ * ((n:ℝ)+1) ≤ Phase.firstBound 1 / (8*Real.pi) * |k| := by
    have hf := Phase.fast_estimate p (mul_ne_zero (freq_ne hk) (by positivity)) (by norm_num) hh
    have eq : |freqScale k * ((n:ℝ)+1)| = (8*Real.pi)/|k| * ((n:ℝ)+1) := by
      rw [freqScale,abs_mul,abs_div,abs_of_pos (by positivity : 0 < 8*Real.pi),
        abs_of_pos (by positivity : 0 < (n:ℝ)+1)]
    rw [eq] at hf
    refine (mul_le_mul_of_nonneg_right hf (by positivity : (0:ℝ) ≤ n+1)).trans_eq ?_
    field_simp
  have hw : ‖p.v h‖ * (|k| + ((n:ℝ)+1)*|h|) ≤
      (Real.exp 2 + Phase.firstBound 1 / (8*Real.pi)) * |k| * |h| := by
    linarith only [mul_le_mul_of_nonneg_right low (abs_nonneg k),
      mul_le_mul_of_nonneg_right high (abs_nonneg h)]
  simpa only [mul_pow] using pow_le_pow_left₀ (by positivity) hw 2

theorem survival_weight (A : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {k h : ℝ}, k ≠ 0 → |h| ≤ 1 →
      1 - survival k A (A+h) ≤ C * (|k| * |h|) := by
  refine ⟨(Real.exp 2 + Phase.firstBound 1 / (8*Real.pi))^2 / Real.exp A,
    by positivity, ?_⟩
  intro k h hk hh
  have hk' := div_ne_zero hk (Real.exp_pos A).ne'
  rw [survival_translate hk]
  refine ((VolumeUVSurvive.loss_bounds (yield_nonneg _ _)
    (yield_summable (freq_ne hk') hh) (survival_product hk' h)).2.trans
      (yield_weight hk' hh)).trans_eq ?_
  rw [abs_div,abs_of_pos (Real.exp_pos A)]
  ring

#print axioms yield_weight
#print axioms survival_weight

end ADM.Gowdy.VolumeUV
