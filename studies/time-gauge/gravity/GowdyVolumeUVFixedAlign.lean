import GowdyVolumeUVFixedKick
import GowdyVolumeUVFixedFront

/-! # Opposite coefficients from integer kicks on nearby slices

After alignment, the remaining coefficient is half the difference
of the original rows. Its squared modulus gives a nonzero mesh tending
to zero, allowing arbitrary target strengths by integer rounding.
-/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Rigidity
open Filter
open scoped Topology
set_option maxHeartbeats 850000
set_option maxRecDepth 2800

theorem opp_coeff {w a g : ℝ} (hw : w ≠ 0) (hg : g ≠ 0) {B G : ℕ → ℝ}
    (hb : Tendsto B atTop (𝓝[≠] a)) (hG : Tendsto G atTop (𝓝 g)) (r : ℝ) :
    ∃ (J : ℕ → ℕ) (H : ℕ → ℝ) (m : ℕ → ℤ),
      (∀ j, newBack w a (B (J j)) (H j) = -newFront w a (B (J j)) (H j)) ∧
      Tendsto (fun j => ((m j : ℝ) * G (J j)) * Complex.normSq
        (newFront w a (B (J j)) (H j))) atTop (𝓝 r) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hb.eventually (transverse hw a))
  let J := fun j : ℕ => j + N
  have hJ : Tendsto J atTop atTop := tendsto_add_atTop_nat N
  have he (j : ℕ) : front w a (B (J j)) ≠ back w a (B (J j)) :=
    hN _ (Nat.le_add_left N j)
  choose H hH using fun j => align_step (he j)
  have hal (j : ℕ) : newBack w a (B (J j)) (H j) = -newFront w a (B (J j)) (H j) := by
    rw [eq_neg_iff_add_eq_zero, add_comm]
    simpa only [mul_one, hH, add_neg_cancel] using
      (relay_sum w a (B (J j)) (H j) (1,1)).symm
  let C := fun j => newFront w a (B (J j)) (H j)
  have hrow (j : ℕ) : C j = (front w a (B (J j)) - back w a (B (J j))) / 2 := by
    have h := newFront_sub w a (B (J j)) (H j)
    rw [hal] at h
    rw [← h]
    unfold C
    ring
  have hcn (j : ℕ) : C j ≠ 0 := by
    rw [hrow]
    exact div_ne_zero (sub_ne_zero.mpr (he j)) (by norm_num)
  have hf0 : front w a a = 1 := by simp [front, Pair.u_init, Pair.v_init]
  have hd0 : front w a a - back w a a = 0 := by simp [back, hf0, turn_self]
  have hct : Tendsto C atTop (𝓝 0) := by
    have ht := (transverse_deriv w a).continuousAt.tendsto.comp
      ((tendsto_nhdsWithin_iff.mp hb).1.comp hJ)
    simpa only [Function.comp_def, hd0, zero_div, ← hrow] using ht.div_const (2 : ℂ)
  have hx : Tendsto (fun j => G (J j) * Complex.normSq (C j)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [Function.comp_def, Complex.normSq_zero, mul_zero] using
        (hG.comp hJ).mul (Complex.continuous_normSq.continuousAt.tendsto.comp hct)
    · filter_upwards [(hG.comp hJ).eventually_ne hg] with j hj
      exact mul_ne_zero hj (mt Complex.normSq_eq_zero.mp (hcn j))
  obtain ⟨m, hm⟩ := round_mul hx r
  refine ⟨J, H, m, hal, ?_⟩
  simpa only [mul_assoc] using hm

#print axioms opp_coeff

end ADM.Gowdy.VolumeUV.Rigidity
