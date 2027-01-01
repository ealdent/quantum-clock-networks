import GowdyVolumeUVReadPair

/-! # Field overlap along an arbitrary sequence with prescribed limiting transit -/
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

variable {k : ℝ}

/-- The limit uses only the limiting transit. Neither exact timing nor
monotonicity of the selected harmonics is required. -/
theorem seq_overlap (hk : k ≠ 0) {a p : ℝ} {b : ℕ → ℝ} {m : ℕ → ℕ}
    (hb : Tendsto b atTop (𝓝 a)) (hm : Tendsto m atTop atTop)
    (ht : Tendsto (fun n => transit (b n) a (m n)) atTop (𝓝 (-p))) :
    Tendsto (fun n => ⟪push 2 ground.val,rotated k (b n) a (m n) (push 2) ground.val⟫_ℂ)
      atTop (𝓝 ((2 - phase (p/k))⁻¹)) := by
  have hB : ∀ᶠ n in atTop, |b n| ≤ |a|+1 ∧ |a| ≤ |a|+1 := by
    filter_upwards [hb.abs.eventually (gt_mem_nhds (by linarith : |a| < |a|+1))] with n hn
    exact ⟨hn.le,by linarith⟩
  have hθ : Tendsto (fun n => -(transit (b n) a (m n) / k)) atTop (𝓝 (p/k)) := by
    simpa only [neg_div,neg_neg] using (ht.div_const k).neg
  have hd (x : Oscillator) :
      Tendsto (fun n => dressed k (b n) a (m n) x) atTop (𝓝 (freeOp (p/k) x)) := by
    have hf := dressed_free_limit (k := fun _ => k) (a := b) (b := fun _ => a)
      (n := m) ((omega_abs_atTop hk).comp hm) hB (tendsto_const_nhds (x := x))
    have hu := (freeOp_joint.tendsto (p/k,x)).comp (hθ.prodMk_nhds (tendsto_const_nhds (x := x)))
    refine hu.congr_dist (hf.congr' ?_)
    filter_upwards with n
    rw [dist_comm,dist_eq_norm]
    rfl
  have hx := hd ground.val
  have hg : freeOp (p/k) ground.val = ground.val := by
    change freeOp _ (ket 0) = ket 0
    rw [freeOp_ket,pow_zero,one_smul]
  rw [hg,tendsto_iff_dist_tendsto_zero] at hx
  rw [← free_push_overlap]
  refine tendsto_const_nhds.inner ((hd (push 2 ground.val)).congr_dist (hx.congr' ?_))
  filter_upwards with n
  have he : dressed k (b n) a (m n) (push 2 ground.val) =
      rotated k (b n) a (m n) (push 2) (dressed k (b n) a (m n) ground.val) := by
    rw [dressed,phased_apply,phased_apply,map_smul,bare_rotated _ _ _ _ (push 2) ground.val]
  rw [he,(rotated k (b n) a (m n) (push 2)).isometry.dist_eq]

#print axioms seq_overlap

end ADM.Gowdy.VolumeUV
