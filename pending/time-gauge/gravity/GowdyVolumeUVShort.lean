import GowdyVolumeUVShortProduct
import GowdyVolumeUVShortLow
import GowdyVolumeUVPhase
import GowdyVolumeUVOde

/-! # A short interval isolates the divergent harmonic translation

The unrotated vacuum changes quadratically with duration. Above an
arbitrary splitting index m, the signed phase correction leaves a
summable tail. Neither estimate depends on the final cutoff J.
-/

noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter Set
open scoped Topology
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
open Weyl (phase phase_norm)

def tailCoeff (K : ℝ) : ℝ := Phase.secondBound 1 * K^2 / (8*Real.pi)^2

theorem tailCoeff_nonneg (K : ℝ) : 0 ≤ tailCoeff K :=
  div_nonneg (mul_nonneg (Phase.secondBound_pos _).le (sq_nonneg _)) (sq_nonneg _)

variable {a b k K : ℝ}

theorem corrected_tail (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hk : k ≠ 0) (hK : |k| ≤ K)
    (n : ℕ) :
    ‖phase (-(theta (omega k n) a b)) * (solve (omega k n) a).vac b - 1‖ ≤
      tailCoeff K / ((n:ℝ)+1)^2 := by
  have he := vacuum_estimate (solve (omega k n) a) (omega_ne hk n) ha hb
  rw [Weyl.phase, Complex.ofReal_neg, neg_mul, mul_comm _ Complex.I, ← neg_mul Complex.I]
  refine he.trans ?_
  rw [omega, div_pow, mul_pow (8*Real.pi), div_div_eq_mul_div, tailCoeff, div_div]
  refine div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ (Phase.secondBound_pos _).le) (by positivity)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg k) hK 2

/-- Error for an arbitrary splitting index without any short-time scaling. -/
theorem cut_error {m J : ℕ} (hm : 0 < m) (hJ : m ≤ J) (ha : |a| ≤ 1)
    (hb : |b| ≤ 1) (hk : k ≠ 0) (hK : |k| ≤ K) :
    ‖(∏ n ∈ Finset.range J, (phase (-(theta (omega k n) a b)) * (solve (omega k n) a).vac b)) -
      phase (-(k * (delta a b * «partial» m)))‖ ≤
      (m:ℝ) * (Real.exp 2 * |b-a|^2) + tailCoeff K / m := by
  let f (n : ℕ) := phase (-(theta (omega k n) a b)) * (solve (omega k n) a).vac b
  have hf (n : ℕ) : ‖f n‖ ≤ 1 := by
    unfold f
    rw [norm_mul, phase_norm, one_mul]
    exact Pair.vac_le _ _
  have hl (n : ℕ) : ‖f n - phase (-(theta (omega k n) a b))‖ ≤ Real.exp 2 * |b-a|^2 := by
    unfold f
    rw [← mul_sub_one, norm_mul, phase_norm, one_mul]
    exact Pair.short_vac _ ha hb
  refine (tail_product hf (tailCoeff_nonneg K) (corrected_tail ha hb hk hK)
    hm hJ (phase_norm _).le).trans ?_
  exact add_le_add (partial_product hk hf hl m) le_rfl

theorem short (K : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ {m J : ℕ} {a b k : ℝ},
    0 < m → m ≤ J → |a| ≤ 1 → |b| ≤ 1 → |b-a| ≤ 1/(m:ℝ) → k ≠ 0 → |k| ≤ K →
    ‖(∏ n ∈ Finset.range J, (phase (-(theta (omega k n) a b)) * (solve (omega k n) a).vac b)) -
      phase (-(k * (delta a b * «partial» m)))‖ ≤ C / m := by
  refine ⟨Real.exp 2 + tailCoeff K,
    add_pos_of_pos_of_nonneg (Real.exp_pos _) (tailCoeff_nonneg _), ?_⟩
  intro m J a b k hm hJ ha hb hlen hk hK
  refine (cut_error hm hJ ha hb hk hK).trans ?_
  rw [add_div]
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  refine add_le_add ?_ le_rfl
  calc
    _ ≤ (m:ℝ) * (Real.exp 2 * (1/(m:ℝ))^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) hlen 2) (Real.exp_pos _).le) hp.le
    _ = _ := by field_simp

#print axioms tailCoeff
#print axioms tailCoeff_nonneg
#print axioms corrected_tail
#print axioms cut_error
#print axioms short

end ADM.Gowdy.VolumeUV
