import GowdyVolumeUVPhaseProd
import GowdyVolumeUVProduct

/-! # Time regularity from complex product overlap bounds

A site may have a linear phase error if its real deficit is quadratic.
After taking the product, the real deficit includes the square of the
summed phase bound. The estimate passes directly to the strong limits.
-/
noncomputable section
namespace ADM.Gowdy.VolumeUVProduct
open Filter Set Product
open scoped Topology InnerProductSpace
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {h : Vacuum H} {f : Word h} {w : ℕ → ℝ}

theorem cutoff_pair (f : Word h) (V W : ℕ → Op H) {N : ℕ} (hN : level f ≤ N) :
    ⟪cutoff h V N (ket f),cutoff h W N (ket f)⟫_ℂ =
      ∏ n ∈ Finset.range N, ⟪V n (f.val n),W n (f.val n)⟫_ℂ := by
  have hf (A : ℕ → Op H) (n : ℕ) (hn : N ≤ n) :
      (change (Finset.range N) A f).val n = h.val := by
    rw [change_apply,if_neg (show n ∉ Finset.range N by simp [hn])]
    exact after_level f n (hN.trans hn)
  rw [cutoff_ket,cutoff_ket,inner_ket _ _ (hf V) (hf W)]
  apply Finset.prod_congr rfl
  intro n hn
  rw [change_apply,change_apply,if_pos hn,if_pos hn]

private theorem unit_sq (hf : ∀ n, ‖f.val n‖ = 1) (V : ℕ → Op H)
    {N : ℕ} (hN : level f ≤ N) : ‖cutoff h V N (ket f)‖^2 = 1 := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),cutoff_pair _ _ _ hN]
  simp only [inner_self_eq_norm_sq_to_K,LinearIsometryEquiv.norm_map,hf]
  simp

/-- The two limiting vectors may be specified independently. -/
theorem tower_gap {V W : ℕ → Op H} {x y : Space h} {r : ℝ}
    (hf : ∀ n, ‖f.val n‖ = 1)
    (hx : Tendsto (fun N => cutoff h V N (ket f)) atTop (𝓝 x))
    (hy : Tendsto (fun N => cutoff h W N (ket f)) atTop (𝓝 y))
    (hs : Summable w) (hw : ∀ n, 0 ≤ w n)
    (ho : ∀ n : ℕ, let z := ⟪V n (f.val n),W n (f.val n)⟫_ℂ; ‖z-1‖ ≤ w n * |r| ∧ 1-z.re ≤ w n * |r|^2) :
    ‖y-x‖^2 ≤ 2 * ((∑' n, w n) + (∑' n, w n)^2) * |r|^2 := by
  let z (n : ℕ) := ⟪V n (f.val n),W n (f.val n)⟫_ℂ
  have hz (n : ℕ) : ‖z n‖ ≤ 1 := by
    exact (norm_inner_le_norm (𝕜 := ℂ) _ _).trans_eq (by
      rw [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map,hf,one_mul])
  have hsum := hs.hasSum.tendsto_sum_nat
  refine le_of_tendsto_of_tendsto ((hy.sub hx).norm.pow 2)
    (((hsum.add (hsum.pow 2)).const_mul 2).mul_const (|r|^2)) ?_
  filter_upwards [eventually_ge_atTop (level f)] with N hN
  have hp := prod_deficit (Finset.range N) z w r (fun n _ => hz n) (fun n _ => hw n)
    (fun n _ => (ho n).1) (fun n _ => (ho n).2)
  rw [norm_sub_rev, norm_sub_sq (𝕜 := ℂ),unit_sq hf V hN,unit_sq hf W hN,cutoff_pair _ _ _ hN]
  change 1 - 2 * (∏ n ∈ Finset.range N, z n).re + 1 ≤ _
  linarith only [hp]

theorem tower_lip {V : ℝ → ℕ → Op H} {Y : ℝ → Space h} {L U : ℝ}
    (hf : ∀ n, ‖f.val n‖ = 1)
    (hy : ∀ b, Tendsto (fun N => cutoff h (V b) N (ket f)) atTop (𝓝 (Y b)))
    (hs : Summable w) (hw : ∀ n, 0 ≤ w n)
    (ho : ∀ b ∈ Icc L U, ∀ c ∈ Icc L U, ∀ n : ℕ,
      let z := ⟪V c n (f.val n),V b n (f.val n)⟫_ℂ
      ‖z-1‖ ≤ w n * |b-c| ∧ 1-z.re ≤ w n * |b-c|^2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b ∈ Icc L U, ∀ c ∈ Icc L U, ‖Y b - Y c‖ ≤ C * |b-c| := by
  let S := ∑' n, w n
  have hS : 0 ≤ S := tsum_nonneg hw
  refine ⟨Real.sqrt (2*(S+S^2)),Real.sqrt_nonneg _,?_⟩
  intro b hb c hc
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  exact tower_gap hf (hy c) (hy b) hs hw (ho b hb c hc)

#print axioms cutoff_pair
#print axioms tower_gap
#print axioms tower_lip

end ADM.Gowdy.VolumeUVProduct
