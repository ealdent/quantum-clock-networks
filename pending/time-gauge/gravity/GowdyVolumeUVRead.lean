import GowdyVolumeUVExcited
import GowdyVolumeUVIsolate
import GowdyVolumeUVUniqueBase

/-! # Reading a reciprocal momentum phase at a distant site

A single sequence of log-area times, independent of k, tests the
same phase p/k at every nonzero signed momentum. The times approach
the prescribed endpoint. The local scalar dressing cancels in the
conjugated excitation. -/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter Set
open Weyl (phase)
open Complex (I)
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 920000
set_option maxRecDepth 3200
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200

def readTime (a p : ℝ) (n : ℕ) : ℝ :=
  Real.log (Real.exp a + p/(8*Real.pi*((n:ℝ)+1)))

private theorem read_time_arg (a p : ℝ) :
    Tendsto (fun n : ℕ => Real.exp a + p/(8*Real.pi*((n:ℝ)+1))) atTop (𝓝 (Real.exp a)) := by
  have hn := tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop (R := ℝ))
  have he := (tendsto_const_nhds (x := p)).div_atTop
    (hn.const_mul_atTop (by positivity : 0 < 8*Real.pi))
  simpa only [add_zero] using he.const_add (Real.exp a)

theorem readTime_limit (a p : ℝ) : Tendsto (readTime a p) atTop (𝓝 a) := by
  have h := (Real.continuousAt_log (Real.exp_pos a).ne').tendsto.comp (read_time_arg a p)
  simpa only [Real.log_exp] using h

theorem readTime_transit (a p : ℝ) :
    ∀ᶠ n : ℕ in atTop, transit (readTime a p n) a n = -p := by
  filter_upwards [(read_time_arg a p).eventually (lt_mem_nhds (Real.exp_pos a))] with n hn
  rw [transit,readTime,Real.exp_log hn]
  have hd : 8*Real.pi*((n:ℝ)+1) ≠ 0 := by positivity
  field_simp
  ring

theorem readTime_dressed {k : ℝ} (hk : k ≠ 0) (a p : ℝ) (j : ℕ) :
    Tendsto (fun n : ℕ => ‖dressed k (readTime a p n) a n (ket j) -
      phase (p/k) ^ j • ket j‖) atTop (𝓝 0) := by
  have h := (readTime_limit a p).abs
  have ht : ∀ᶠ n in atTop, |readTime a p n| ≤ |a|+1 ∧ |a| ≤ |a|+1 := by
    filter_upwards [h.eventually (gt_mem_nhds (by linarith : |a| < |a|+1))] with n hn
    exact ⟨hn.le,by linarith⟩
  have hf := dressed_free_limit (k := fun _ => k) (a := readTime a p) (b := fun _ => a)
    (n := fun n => n) (omega_abs_atTop hk) ht (tendsto_const_nhds (x := ket j))
  refine hf.congr' ?_
  filter_upwards [readTime_transit a p] with n hn
  rw [freeOp_ket,hn,neg_div,neg_neg]

theorem rotated_excite_bound (k c a : ℝ) (n : ℕ) (z : ℂ) :
    ‖Product.site ground n (rotated k c a n R) Ω - z • excite n Ω‖ ≤
      ‖dressed k c a n (ket 0) - ket 0‖ + ‖dressed k c a n (ket 1) - z • ket 1‖ := by
  rw [excite,vacuum_site_norm,R_zero]
  have he : rotated k c a n R (dressed k c a n (ket 0)) = dressed k c a n (ket 1) := by
    rw [← R_zero,dressed,phased_apply,phased_apply,map_smul,bare_rotated]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (dressed k c a n (ket 1)) _).trans
    (add_le_add ?_ le_rfl)
  rw [← he,← map_sub,LinearIsometryEquiv.norm_map,norm_sub_rev]

theorem high_read_time (a p : ℝ) {k : ℝ} (hk : k ≠ 0) :
    Tendsto (fun n => ‖Product.site ground n (rotated k (readTime a p n) a n R) Ω -
      phase (p/k) • excite n Ω‖) atTop (𝓝 0) := by
  have hh := (readTime_dressed hk a p 0).add (readTime_dressed hk a p 1)
  simp only [pow_zero,one_smul,pow_one,add_zero] at hh
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun n => rotated_excite_bound k (readTime a p n) a n (phase (p/k))) hh

theorem high_read (a p : ℝ) :
    ∃ c : ℕ → ℝ, ∀ k : ℝ, k ≠ 0 →
      Tendsto (fun n => ‖Product.site ground n (rotated k (c n) a n R) Ω -
        phase (p/k) • excite n Ω‖) atTop (𝓝 0) :=
  ⟨readTime a p,fun _ hk => high_read_time a p hk⟩

#print axioms readTime
#print axioms readTime_limit
#print axioms readTime_transit
#print axioms readTime_dressed
#print axioms rotated_excite_bound
#print axioms high_read_time
#print axioms high_read

end ADM.Gowdy.VolumeUV
