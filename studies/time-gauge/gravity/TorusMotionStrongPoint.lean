import TorusMotionStrongBase
import TorusMotionComplement

/-! # Pointwise recovery and the complementary estimate with a perturbed trace

The same trace comparison works for both the flat and homogeneous metrics.
In the difference estimate the trace test is taken at the moved point,
so the coefficient difference multiplies only the original momentum. -/
noncomputable section
namespace ADM.Quantum.Motion.Strong
open TorusSpace Wheeler
open TorusAtlas (Atlas Ball)
open TorusLapse (Cap)
open Real (exp sqrt)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c K A : ℝ} {u : Atlas s c} {d d' : TorusAtlas.State}

private theorem trace_change {Q T : Tensor R} (B : Tensor R)
    (ht : ∀ x, Cap x (T - Q) (1/36)) :
    L (pair Q B) ≤ L (pair B T) + M B / 4 := by
  have he : pair Q B = pair B T - pair (T - Q) B := by
    rw [pair_comm B T, sub_pair, sub_sub_cancel]
  rw [he]
  exact (gauge_L_sub _ _).trans (add_le_add le_rfl ((gauge_pair_cap ht B).trans_eq (by ring)))

private theorem gradient_le (X : Tensor R) : G X ≤ H2 X :=
  (le_add_of_nonneg_left (M_nonneg X)).trans (le_add_of_nonneg_right (J_nonneg X))

private theorem size_nonneg (X : Tensor R) : 0 ≤ H2 X :=
  (G_nonneg X).trans (gradient_le X)

/-- The tolerance only enters through the norm of the corrected momentum.
The resulting estimate also applies at zero excess. -/
theorem recover (hk : 0 < K) (hd : Ball s u.t d) (ha : Absorbed u d K)
    (hq : ∀ x, Cap x ((g (u.core (low d))).q - delta) (1/256000))
    (ht : ∀ x, Cap x (scalarTest u d - delta) (1/72))
    (hs : L (scalarSource u d) ≤ K * H2 (waveQ d)) :
    M (waveP u d) ≤ 74 * K * (sqrt (excess u d) + H2 (waveQ d)) := by
  have hc : ∀ x, Cap x (scalarTest u d - (g (u.core (low d))).q) (1/36) := by
    intro x
    have h := (ht x).minus (hq x)
    rw [sub_sub_sub_cancel_right] at h
    exact h.le (by norm_num)
  have htr := trace_change (waveP u d) hc
  rw [scalar_wave hd] at htr
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨f, _, _, hf⟩ := ha.choose (ε / (74 * K)) (by positivity)
  have he := mul_div_cancel₀ ε (by positivity : (74 : ℝ) * K ≠ 0)
  linarith only [gauge_recover (low_q_const hd) hq (waveP u d) f, htr, hs, hf, he,
    W_nonneg (grad chart f), mul_nonneg hk.le (size_nonneg (waveQ d))]

/-- Restoring the free part costs the reciprocal of the scale factor. -/
theorem free (hd : Ball s u.t d) (hr : exp (2*d.1) ≤ A)
    (hb : M (waveP u d) ≤ 74 * K * (sqrt (excess u d) + H2 (waveQ d))) :
    M (freeP d) ≤ 74 * A * K * (sqrt (excess u d) + H2 (waveQ d)) := by
  have hp := M_projection (waveP_complement hd) (freeP_free d)
  rw [abs_of_pos (Real.exp_pos _)] at hp
  calc
    M (freeP d) = exp (2*d.1) * (exp (-(2*d.1)) * M (freeP d)) := by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ A * (74 * K * (sqrt (excess u d) + H2 (waveQ d))) :=
      mul_le_mul hr (hp.trans hb) (mul_nonneg (Real.exp_pos _).le (M_nonneg _))
        ((Real.exp_pos _).le.trans hr)
    _ = _ := by ring

/-- The same flat estimate handles a point and a difference. The error e is
zero at a point and accounts for the changing scalar test in a difference. -/
private theorem shifted {B T : Tensor R} {r m e : ℝ} (d : TorusAtlas.State)
    (h : M B ≤ 2 * (L (pair delta B) + W (divT chart B) + |r| * M (freeP d)))
    (ht : ∀ x, Cap x (T - delta) (1/72))
    (hs : L (pair B T) ≤ m * H2 (waveQ d) + e)
    (hw : W (divT chart B) ≤ m * G (waveQ d)) (hr : |r| ≤ m) :
    M B ≤ 8 * m * waveSize d + 4 * e := by
  have hm := (abs_nonneg _).trans hr
  have htr := trace_change (Q := delta) (T := T) B (fun x => (ht x).le (by norm_num))
  unfold waveSize
  linarith only [h, htr, hs, hw, mul_le_mul_of_nonneg_left (gradient_le (waveQ d)) hm,
    mul_le_mul_of_nonneg_right hr (M_nonneg (freeP d)), mul_nonneg hm (M_nonneg (freeP d))]

/-- The unreduced wave momentum is bounded in terms of the two free waves. -/
theorem point (hd : Ball s u.t d) (hk : K ≤ A) (hr : exp (-(2*d.1)) ≤ A)
    (ht : ∀ x, Cap x (scalarTest u d - delta) (1/72))
    (hs : L (scalarSource u d) ≤ K * H2 (waveQ d))
    (hw : W (divT chart (waveP u d)) ≤ K * G (waveQ d)) :
    M (waveP u d) ≤ 8 * A * waveSize d := by
  have h := M_shifted (waveP_complement hd) (freeP_free d)
  refine (shifted (m := A) (e := 0) d h ht ?_ ?_ ?_).trans_eq (by rw [mul_zero, add_zero])
  · rw [scalar_wave hd, add_zero]
    exact hs.trans (mul_le_mul_of_nonneg_right hk (size_nonneg _))
  · exact hw.trans (mul_le_mul_of_nonneg_right hk (G_nonneg _))
  · rwa [abs_of_pos (Real.exp_pos _)]

/-- The fixed free tensor cancels up to its change of scale. No bound on
the wave momentum at the moved point d' is needed. -/
theorem difference (hd' : Ball s u.t d') (hd : Ball s u.t d) (hv : freeP d' = freeP d)
    (hk : K ≤ A) (hr : |exp (-(2*d'.1)) - exp (-(2*d.1))| ≤ A * ‖d' - d‖)
    (ht : ∀ x, Cap x (scalarTest u d' - delta) (1/72))
    (hc : ∀ x, Cap x (scalarTest u d' - scalarTest u d) (K * ‖d' - d‖))
    (hs : L (scalarSource u d' - scalarSource u d) ≤ K * ‖d' - d‖ * H2 (waveQ d))
    (hw : W (divT chart (waveP u d' - waveP u d)) ≤ K * ‖d' - d‖ * G (waveQ d))
    (hb : M (waveP u d) ≤ 8 * A * waveSize d) :
    M (waveP u d' - waveP u d) ≤ (8*A + 288*A^2) * ‖d' - d‖ * waveSize d := by
  have h' := waveP_complement hd'
  rw [hv] at h'
  have h := M_shifted_sub h' (waveP_complement hd) (freeP_free d)
  have he : pair (waveP u d' - waveP u d) (scalarTest u d') =
      scalarSource u d' - scalarSource u d - pair (scalarTest u d' - scalarTest u d) (waveP u d) := by
    rw [sub_pair, scalar_wave hd', sub_pair, pair_comm (scalarTest u d'),
      pair_comm (scalarTest u d), scalar_wave hd]
    abel
  have hm := mul_le_mul_of_nonneg_right hk (norm_nonneg (d' - d))
  have hp := (abs_nonneg _).trans hr
  refine (shifted (e := 9 * (A * ‖d' - d‖) * (8 * A * waveSize d)) d h ht ?_ ?_ hr).trans_eq
    (by ring)
  · rw [he]
    refine (gauge_L_sub _ _).trans (add_le_add
      (hs.trans (mul_le_mul_of_nonneg_right hm (size_nonneg _))) ?_)
    exact (gauge_pair_cap hc _).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left hm (by norm_num)) hb (M_nonneg _) (by positivity))
  · exact hw.trans (mul_le_mul_of_nonneg_right hm (G_nonneg _))

#print axioms recover
#print axioms free
#print axioms point
#print axioms difference
end ADM.Quantum.Motion.Strong
