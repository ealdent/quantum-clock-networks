import GowdyVolumeTraceDerivative

/-! # Uniform continuity in operator norm and consistency of bandwidths -/

noncomputable section
namespace ADM.Gowdy.VolumeTrace
open History MeasureTheory Set Filter ArealFourier ArealWindow
open scoped Topology InnerProductSpace ComplexConjugate ENNReal
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000
set_option synthInstance.maxSize 3200
set_option synthInstance.maxHeartbeats 250000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {R : ℝ} {x : Kin E}

theorem T_eq (hx : Band R x) {R' : ℝ} (hx' : Band R' x) (c : ℝ) :
    T R c x = T R' c x := by
  rw [T_integral hx,T_integral hx']

theorem T_cut (R c : ℝ) (x : Kin E) : T R c (cut R x) = T R c x := by
  rw [T_apply,T_apply]
  congr 1
  apply integral_congr_ae
  filter_upwards [(cut_ae R x).filter_mono ae_restrict_le,
    self_mem_ae_restrict (measurableSet_Icc (a := -R) (b := R))] with k hk hs
  rw [hk,indicator_of_mem hs]

theorem T_modulate (R c a : ℝ) (x : Kin E) :
    T R c (ArealFree.W 0 a x) = T R (c-a) x := by
  rw [T_apply,T_apply]
  congr 1
  apply integral_congr_ae
  filter_upwards [(ArealFree.W_ae 0 a x).filter_mono ae_restrict_le] with k hk
  rw [hk,zero_div,sub_zero,smul_smul,← Weyl.phase_add,show -c*k + a*k = -(c-a)*k by ring]

private theorem phase_bound (c d k : ℝ) :
    ‖Weyl.phase (-c*k) - Weyl.phase (-d*k)‖ ≤ |k| * ‖c-d‖ := by
  have h (r : ℝ) : HasDerivAt (fun t => Weyl.phase (t*k))
      (Weyl.phase (r*k) * ((k:ℂ) * Complex.I)) r := by
    simpa only [Weyl.phase,one_mul] using
      (((((hasDerivAt_id' r).mul_const k).ofReal_comp).mul_const Complex.I).cexp)
  have hn (r : ℝ) : ‖Weyl.phase (r*k) * ((k:ℂ) * Complex.I)‖ ≤ |k| := by
    rw [norm_mul,Weyl.phase_norm,one_mul,norm_mul,Complex.norm_I,mul_one,
      Complex.norm_real,Real.norm_eq_abs]
  have he : ‖Weyl.phase (-c*k) - Weyl.phase (-d*k)‖ ≤ |k| * ‖-c - -d‖ :=
    convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u _ => (h u).hasDerivWithinAt) (fun u _ => hn u) (mem_univ (-d)) (mem_univ (-c))
  rwa [neg_sub_neg,norm_sub_rev d c] at he

omit [CompleteSpace E] in
private theorem cut_sub (R c d : ℝ) (x : Kin E) :
    ‖cut R (ArealFree.W 0 (-c) x) - cut R (ArealFree.W 0 (-d) x)‖ ≤
      (|R| * ‖c-d‖) * ‖x‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (cut R (ArealFree.W 0 (-c) x)) (cut R (ArealFree.W 0 (-d) x)),
    cut_ae R (ArealFree.W 0 (-c) x),cut_ae R (ArealFree.W 0 (-d) x),
    ArealFree.W_ae 0 (-c) x,ArealFree.W_ae 0 (-d) x] with k hs hc hd h₁ h₂
  rw [hs,Pi.sub_apply,hc,hd]
  by_cases hk : k ∈ Icc (-R) R
  · rw [indicator_of_mem hk,indicator_of_mem hk,h₁,h₂,zero_div,sub_zero,← sub_smul,norm_smul]
    have h : |k| ≤ |R| := (abs_le.mpr hk).trans (le_abs_self _)
    exact mul_le_mul_of_nonneg_right ((phase_bound c d k).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg _))) (norm_nonneg _)
  rw [indicator_of_notMem hk,indicator_of_notMem hk,sub_self,norm_zero]
  positivity

theorem T_sub_le (R c d : ℝ) :
    ‖T (E := E) R c - T R d‖ ≤ Real.sqrt (R/Real.pi) * |R| * ‖c-d‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  have h := T_bound R 0 (cut R (ArealFree.W 0 (-c) x) - cut R (ArealFree.W 0 (-d) x))
  rw [map_sub,T_cut,T_cut,T_modulate,T_modulate,zero_sub,zero_sub,neg_neg,neg_neg] at h
  rw [ContinuousLinearMap.sub_apply]
  refine h.trans ((mul_le_mul_of_nonneg_left (cut_sub R c d x)
    (Real.sqrt_nonneg _)).trans_eq ?_)
  ring

theorem T_operator_continuous (R : ℝ) : Continuous (T (E := E) R) := by
  have h : LipschitzWith ⟨Real.sqrt (R/Real.pi) * |R|,by positivity⟩ (T (E := E) R) := by
    apply LipschitzWith.of_dist_le_mul
    intro c d
    erw [dist_eq_norm (T (E := E) R c) (T R d),dist_eq_norm c d]
    exact T_sub_le R c d
  exact h.continuous

#print axioms T_eq
#print axioms T_cut
#print axioms T_modulate
#print axioms T_sub_le
#print axioms T_operator_continuous

end ADM.Gowdy.VolumeTrace
