import GowdyVolumeUVReadSeq

/-! # Reading the transit phase with a converging detector gain -/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter Set
open scoped Topology InnerProductSpace
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
open Product (Op)
open scoped ComplexConjugate
open Weyl (phase)

theorem free_push_overlap_gain (g t : ℝ) :
    ⟪push g ground.val,freeOp t (push g ground.val)⟫_ℂ =
      (1 + ((g:ℂ)/2)^2 * (1 - phase t))⁻¹ := by
  change ⟪push g (ket 0),freeOp t (push g (ket 0))⟫_ℂ = _
  have he : (kickLabel g vacLabel).val.2 = Complex.I * ((g:ℂ)/2) := by
    simp only [kickLabel_val,kick,vacLabel]
    ring
  have hn : (‖Complex.I * ((g:ℂ)/2)‖:ℂ)^2 = ((g:ℂ)/2)^2 := by
    rw [norm_mul,Complex.norm_I,one_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,
      Complex.norm_two,Complex.ofReal_div,Complex.ofReal_ofNat,div_pow,
      ← Complex.ofReal_pow,sq_abs,Complex.ofReal_pow,div_pow]
  rw [push_vacuum,free_ray_overlap,he,hn]

variable {k : ℝ}

private theorem moving_dressed_limit (hk : k ≠ 0) {a p : ℝ} {b : ℕ → ℝ} {m : ℕ → ℕ}
    (hb : Tendsto b atTop (𝓝 a)) (hm : Tendsto m atTop atTop)
    (ht : Tendsto (fun n => transit (b n) a (m n)) atTop (𝓝 (-p)))
    {X : ℕ → Oscillator} {x : Oscillator} (hX : Tendsto X atTop (𝓝 x)) :
    Tendsto (fun n => dressed k (b n) a (m n) (X n)) atTop (𝓝 (freeOp (p/k) x)) := by
  have hB : ∀ᶠ n in atTop, |b n| ≤ |a|+1 ∧ |a| ≤ |a|+1 := by
    filter_upwards [hb.abs.eventually (gt_mem_nhds (by linarith : |a| < |a|+1))] with n hn
    exact ⟨hn.le,by linarith⟩
  have hθ : Tendsto (fun n => -(transit (b n) a (m n) / k)) atTop (𝓝 (p/k)) := by
    simpa only [neg_div,neg_neg] using (ht.div_const k).neg
  have hf := dressed_free_limit (k := fun _ => k) (a := b) (b := fun _ => a)
    (n := m) ((omega_abs_atTop hk).comp hm) hB hX
  have hu := (freeOp_joint.tendsto (p/k,x)).comp (hθ.prodMk_nhds (tendsto_const_nhds (x := x)))
  refine hu.congr_dist (hf.congr' ?_)
  filter_upwards with n
  rw [dist_comm,dist_eq_norm]
  rfl

private theorem push_ground_limit {g : ℝ} {G : ℕ → ℝ} (hG : Tendsto G atTop (𝓝 g)) :
    Tendsto (fun n => push (G n) ground.val) atTop (𝓝 (push g ground.val)) := by
  have h := (push_joint.tendsto (g,ground.val)).comp
    (hG.prodMk_nhds (tendsto_const_nhds (x := ground.val)))
  simpa only [Function.comp_def] using h

/-- At close slices the gain can vary with the selected harmonic.
The limiting response depends only on its limit and the transit phase. -/
theorem seq_overlap_gain (hk : k ≠ 0) {a p : ℝ} {b : ℕ → ℝ} {m : ℕ → ℕ}
    (hb : Tendsto b atTop (𝓝 a)) (hm : Tendsto m atTop atTop)
    (ht : Tendsto (fun n => transit (b n) a (m n)) atTop (𝓝 (-p)))
    {g : ℝ} {G : ℕ → ℝ} (hG : Tendsto G atTop (𝓝 g)) :
    Tendsto (fun n => ⟪push g ground.val,rotated k (b n) a (m n) (push (G n)) ground.val⟫_ℂ)
      atTop (𝓝 ((1 + ((g:ℂ)/2)^2 * (1 - phase (p/k)))⁻¹)) := by
  have hx := moving_dressed_limit hk hb hm ht (tendsto_const_nhds (x := ground.val))
  have hg : freeOp (p/k) ground.val = ground.val := by
    change freeOp _ (ket 0) = ket 0
    rw [freeOp_ket,pow_zero,one_smul]
  have hp := moving_dressed_limit hk hb hm ht (push_ground_limit hG)
  rw [hg,tendsto_iff_dist_tendsto_zero] at hx
  rw [← free_push_overlap_gain]
  refine tendsto_const_nhds.inner (hp.congr_dist (hx.congr' ?_))
  filter_upwards with n
  have he : dressed k (b n) a (m n) (push (G n) ground.val) =
      rotated k (b n) a (m n) (push (G n)) (dressed k (b n) a (m n) ground.val) := by
    rw [dressed,phased_apply,phased_apply,map_smul,bare_rotated _ _ _ _ (push (G n)) ground.val]
  rw [he,(rotated k (b n) a (m n) (push (G n))).isometry.dist_eq]

#print axioms free_push_overlap_gain
#print axioms seq_overlap_gain

end ADM.Gowdy.VolumeUV
