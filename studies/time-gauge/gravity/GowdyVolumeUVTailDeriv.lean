import GowdyVolumeUVProductComp

/-! # First-order cutoff error on finite words

A quadratic modulus on complex vacuum overlaps yields an arbitrarily
small linear modulus on the omitted part of the tensor product. The
cutoff threshold is independent of the time increment. -/
noncomputable section
namespace ADM.Gowdy.VolumeUVProduct
open Filter Product
open scoped InnerProductSpace Topology
set_option maxHeartbeats 640000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {h : Vacuum H} {f : Word h} {d : ℕ → ℝ}

theorem scaled_tail (f : Word h) (hs : Summable d) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ n ≥ m, ∀ (U : ℕ → Op H) (r : ℝ),
      (∀ i, ‖⟪h.val, U i h.val⟫_ℂ - 1‖ ≤ d i * |r|^2) →
      dist (cutoff h U m (ket f)) (cutoff h U n (ket f)) ≤ ε * |r| := by
  let w i := 2 * ‖ket f‖^2 * d i
  have hw : Summable w := hs.mul_left _
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hw.hasSum.tendsto_sum_nat.cauchySeq
    (ε^2) (by positivity)
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (level f)] with m hm hf
  intro n hmn U r hU
  have hh := hN n (hm.trans hmn) m hm
  rw [Real.dist_eq, ← Finset.sum_Ico_eq_sub _ hmn] at hh
  have hsum : (∑ i ∈ Finset.Ico m n, w i) ≤ ε^2 := (le_abs_self _).trans hh.le
  simp only [w, ← Finset.mul_sum] at hsum
  apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
  refine (dist_bound h U f (fun i hi => after_level f i (hf.trans hi)) hmn).trans ?_
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hU i)
    (by positivity : 0 ≤ 2 * ‖ket f‖^2)).trans ?_
  rw [← Finset.sum_mul, ← mul_assoc, mul_pow ε]
  exact mul_le_mul_of_nonneg_right hsum (sq_nonneg _)

theorem derivative_tail {U : ℝ → ℕ → Op H} {Y : ℝ → Space h} {a : ℝ}
    (hy : ∀ b, Tendsto (fun N => cutoff h (U b) N (ket f)) atTop (𝓝 (Y b)))
    (hs : Summable d)
    (hb : ∀ᶠ b in 𝓝 a, ∀ n : ℕ, ‖⟪h.val, U b n h.val⟫_ℂ - 1‖ ≤ d n * |b-a|^2)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ᶠ b in 𝓝 a,
      ‖cutoff h (U b) N (ket f) - Y b‖ ≤ ε * |b-a| := by
  filter_upwards [scaled_tail f hs he] with N hN
  filter_upwards [hb] with b hbu
  rw [← dist_eq_norm]
  refine le_of_tendsto (tendsto_const_nhds.dist (hy b)) ?_
  filter_upwards [eventually_ge_atTop N] with n hn using hN n hn (U b) (b-a) hbu

#print axioms scaled_tail
#print axioms derivative_tail

end ADM.Gowdy.VolumeUVProduct
