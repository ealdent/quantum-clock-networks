import GowdyVolumeUVRead
import GowdyVolumeUVPush

/-! # Momentum phase from a pair of field tests

Use the same momentum-independent nearby times as for a distant
excitation. The common scalar dressing cancels in conjugation.
-/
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

/-- Strong convergence of a single dressed mode along the reading times. -/
theorem readTime_dressed_apply (hk : k ≠ 0) (a p : ℝ) (x : Oscillator) :
    Tendsto (fun n => dressed k (readTime a p n) a n x) atTop (𝓝 (freeOp (p/k) x)) := by
  have ht : ∀ᶠ n in atTop, |readTime a p n| ≤ |a|+1 ∧ |a| ≤ |a|+1 := by
    filter_upwards [(readTime_limit a p).abs.eventually
      (gt_mem_nhds (by linarith : |a| < |a|+1))] with n hn
    exact ⟨hn.le,by linarith⟩
  have hf := dressed_free_limit (k := fun _ => k) (a := readTime a p) (b := fun _ => a)
    (n := fun n => n) (omega_abs_atTop hk) ht (tendsto_const_nhds (x := x))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine hf.congr' ?_
  filter_upwards [readTime_transit a p] with n hn
  rw [hn,neg_div,neg_neg]

/-- The limiting conjugation for any one-mode test. -/
theorem readTime_rotated (hk : k ≠ 0) (a p : ℝ) (W : Op Oscillator) (x : Oscillator) :
    Tendsto (fun n => rotated k (readTime a p n) a n W x) atTop
      (𝓝 (freeOp (p/k) (W (freeOp (-(p/k)) x)))) := by
  let y := freeOp (-(p/k)) x
  have hx : freeOp (p/k) y = x := by
    unfold y
    rw [← freeOp_adj, LinearIsometryEquiv.apply_symm_apply]
  have h := readTime_dressed_apply hk a p y
  rw [hx,tendsto_iff_dist_tendsto_zero] at h
  refine (readTime_dressed_apply hk a p (W y)).congr_dist (h.congr' ?_)
  filter_upwards with n
  have he : dressed k (readTime a p n) a n (W y) =
      rotated k (readTime a p n) a n W (dressed k (readTime a p n) a n y) := by
    rw [dressed,phased_apply,phased_apply,map_smul,bare_rotated _ _ _ _ W y]
  rw [he,(rotated k (readTime a p n) a n W).isometry.dist_eq]

theorem free_ray_overlap (t : ℝ) (z : Labels) :
    ⟪ray z,freeOp t (ray z)⟫_ℂ =
      (1 + (‖z.val.2‖:ℂ)^2 * (1 - phase t))⁻¹ := by
  have h : ‖z.val.1‖^2 - ‖phase t * z.val.2‖^2 = 1 := by
    rw [norm_mul,Weyl.phase_norm,one_mul]
    exact z.property
  let v : Labels := ⟨(z.val.1,phase t * z.val.2),h⟩
  rw [freeOp_ray]
  change ⟪ray z,ray v⟫_ℂ = _
  rw [ray_inner]
  change (conj z.val.1 * z.val.1 - conj z.val.2 * (phase t * z.val.2))⁻¹ = _
  rw [mul_left_comm (conj z.val.2),Complex.conj_mul',Complex.conj_mul']
  have hd : (‖z.val.1‖:ℂ)^2 - (‖z.val.2‖:ℂ)^2 = 1 := by exact_mod_cast z.property
  congr 1
  linear_combination hd

theorem free_push_overlap (t : ℝ) :
    ⟪push 2 ground.val,freeOp t (push 2 ground.val)⟫_ℂ = (2 - phase t)⁻¹ := by
  change ⟪push 2 (ket 0),freeOp t (push 2 (ket 0))⟫_ℂ = _
  have he : (kickLabel 2 vacLabel).val.2 = Complex.I := by
    simp only [kickLabel_val,kick,vacLabel,Complex.ofReal_ofNat]
    ring
  rw [push_vacuum,free_ray_overlap,he,Complex.norm_I,Complex.ofReal_one,one_pow,one_mul]
  congr 1
  ring

/-- The positive sign in the phase corresponds to transporting from the
nearby time back to the fixed reading slice. -/
theorem double_overlap (hk : k ≠ 0) (a p : ℝ) :
    Tendsto (fun n => ⟪push 2 ground.val,rotated k (readTime a p n) a n (push 2) ground.val⟫_ℂ)
      atTop (𝓝 ((2 - phase (p/k))⁻¹)) := by
  have hs : freeOp (-(p/k)) ground.val = ground.val := by
    change freeOp _ (ket 0) = ket 0
    rw [freeOp_ket,pow_zero,one_smul]
  have ht := readTime_rotated hk a p (push 2) ground.val
  rw [hs] at ht
  rw [← free_push_overlap]
  exact tendsto_const_nhds.inner ht

/-- The scalar overlap alone determines the reciprocal momentum phase. -/
theorem double_overlap_phase (hk : k ≠ 0) (a p : ℝ) :
    Tendsto (fun n => 2 -
      (⟪push 2 ground.val,rotated k (readTime a p n) a n (push 2) ground.val⟫_ℂ)⁻¹)
      atTop (𝓝 (phase (p/k))) := by
  have hn : (2:ℂ) - phase (p/k) ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    have he := congrArg norm h
    rw [Complex.norm_two,Weyl.phase_norm] at he
    norm_num at he
  simpa only [inv_inv, sub_sub_cancel] using
    ((double_overlap hk a p).inv₀ (inv_ne_zero hn)).const_sub 2

#print axioms double_overlap_phase
#print axioms readTime_dressed_apply
#print axioms readTime_rotated
#print axioms free_ray_overlap
#print axioms free_push_overlap
#print axioms double_overlap

end ADM.Gowdy.VolumeUV
