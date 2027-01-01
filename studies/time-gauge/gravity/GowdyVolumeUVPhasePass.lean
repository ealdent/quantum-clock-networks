import GowdyVolumeUVPhaseProd
import GowdyVolumeUVDerivativeProduct

/-! # Strong derivative with summable first-order phases

Individual vacuum overlaps may have a linear imaginary part. Their
quadratic real deficits still give a small linear error in Hilbert norm
beyond a common cutoff, even on words of arbitrary norm.
-/

noncomputable section
namespace ADM.Gowdy.VolumeUVProduct
open Filter Product
open scoped Topology InnerProductSpace
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {h : Vacuum H} {f : Word h} {w : ℕ → ℝ}

theorem phase_cutoff_dist (f : Word h) (U : ℕ → Op H) {N M : ℕ}
    (hf : ∀ i ≥ N, f.val i = h.val) (hn : N ≤ M) :
    dist (cutoff h U N (ket f)) (cutoff h U M (ket f)) ^ 2 =
      ‖ket f‖^2 * (2 * (1 - (∏ i ∈ Finset.Ico N M, ⟪h.val,U i h.val⟫_ℂ).re)) := by
  have hi : ⟪ket f,ket f⟫_ℂ = ((‖ket f‖^2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow]
    exact inner_self_eq_norm_sq_to_K _
  rw [dist_eq_norm,norm_sub_sq (𝕜 := ℂ),cutoff_inner h U f hf hn,hi,
    LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map]
  let Z := ∏ i ∈ Finset.Ico N M, ⟪h.val,U i h.val⟫_ℂ
  change ‖ket f‖^2 - 2 * (((‖ket f‖^2 : ℝ) : ℂ) * Z).re + ‖ket f‖^2 = _
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  unfold Z
  ring

theorem phase_scaled_tail (f : Word h) (hw : Summable w) (hw0 : ∀ n, 0 ≤ w n)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ M ≥ N, ∀ (U : ℕ → Op H) (r : ℝ),
      (∀ n : ℕ, let z := ⟪h.val,U n h.val⟫_ℂ; ‖z-1‖ ≤ w n * |r| ∧ 1-z.re ≤ w n * |r|^2) →
      dist (cutoff h U N (ket f)) (cutoff h U M (ket f)) ≤ ε * |r| := by
  let δ := ε / (‖ket f‖ + 1)
  have hp : 0 < δ := by unfold δ; positivity
  have hd : ‖ket f‖ * δ ≤ ε := by
    have heq : (‖ket f‖ + 1) * δ = ε := mul_div_cancel₀ _ (by positivity)
    linarith only [hp,heq]
  filter_upwards [prod_small hw hw0 hp,eventually_ge_atTop (level f)] with N hN hf
  intro M hM U r hU
  have hn (i : ℕ) : ‖⟪h.val,U i h.val⟫_ℂ‖ ≤ 1 :=
    (norm_inner_le_norm _ _).trans_eq (by rw [LinearIsometryEquiv.norm_map,h.property,one_mul])
  have hb := hN M hM (fun i => ⟪h.val,U i h.val⟫_ℂ) r (fun i _ => hn i)
    (fun i _ => (hU i).1) (fun i _ => (hU i).2)
  apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
  rw [phase_cutoff_dist f U (fun i hi => after_level f i (hf.trans hi)) hM]
  refine (mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans ?_
  rw [← mul_pow,← mul_assoc]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hd (abs_nonneg _)) 2

theorem phase_tail {U : ℝ → ℕ → Op H} {Y : ℝ → Space h} {a : ℝ}
    (hy : ∀ b, Tendsto (fun N => cutoff h (U b) N (ket f)) atTop (𝓝 (Y b)))
    (hw : Summable w) (hw0 : ∀ n, 0 ≤ w n)
    (hb : ∀ᶠ b in 𝓝 a, ∀ n : ℕ, let z := ⟪h.val,U b n h.val⟫_ℂ; ‖z-1‖ ≤ w n * |b-a| ∧ 1-z.re ≤ w n * |b-a|^2)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ᶠ b in 𝓝 a,
      ‖cutoff h (U b) N (ket f) - Y b‖ ≤ ε * |b-a| := by
  filter_upwards [phase_scaled_tail f hw hw0 he] with N hN
  filter_upwards [hb] with b hbu
  rw [← dist_eq_norm]
  refine le_of_tendsto (tendsto_const_nhds.dist (hy b)) ?_
  filter_upwards [eventually_ge_atTop N] with M hM using hN M hM (U b) (b-a) hbu

theorem product_derivative_phase {f : Word h} {U : ℝ → ℕ → Op H} {Y : ℝ → Space h}
    {a : ℝ} {d : ℕ → H} {w : ℕ → ℝ}
    (hs : ∀ n x, U a n x = x) (hc : ∀ n x, Continuous (fun b => U b n x))
    (hd : ∀ n, HasDerivAt (fun b => U b n (f.val n)) (d n) a)
    (hy : ∀ b, Tendsto (fun N => cutoff h (U b) N (ket f)) atTop (𝓝 (Y b)))
    (hw : Summable w) (hw0 : ∀ n, 0 ≤ w n)
    (hb : ∀ᶠ b in 𝓝 a, ∀ n : ℕ, let z := ⟪h.val,U b n h.val⟫_ℂ; ‖z-1‖ ≤ w n * |b-a| ∧ 1-z.re ≤ w n * |b-a|^2) :
    ∃ y : Space h, Tendsto (fun N => ∑ n ∈ Finset.range N, slot f n (d n))
      atTop (𝓝 y) ∧ HasDerivAt Y y a := by
  have ha (N : ℕ) : cutoff h (U a) N (ket f) = ket f := by
    rw [cutoff_ket]
    apply congrArg ket
    apply Subtype.ext
    funext n
    simp [change_apply,hs]
  have he : ket f = Y a := tendsto_nhds_unique
    ((tendsto_const_nhds (x := ket f)).congr (fun n => (ha n).symm)) (hy a)
  exact pass_derivative (X := fun N b => cutoff h (U b) N (ket f))
    (cutoff_derivative (f := f) hs hc hd) (fun N => (ha N).trans he)
    (fun _ hε => phase_tail (f := f) hy hw hw0 hb hε)

#print axioms phase_cutoff_dist
#print axioms phase_scaled_tail
#print axioms phase_tail
#print axioms product_derivative_phase

end ADM.Gowdy.VolumeUVProduct
