import GowdyVolumeCompressBase

/-! # Modulation transports one half-line test to every threshold -/

noncomputable section
namespace ADM.Gowdy.VolumeCompress
open History MeasureTheory Set Filter ArealEnergy ArealFourier ArealWindow ArealHardy
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1050000
set_option maxRecDepth 3000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem event_modulate {S : Set ℝ} (hS : MeasurableSet S) (a : ℝ) (x : Kin E) :
    event hS (ArealFree.W 0 a x) = ArealFree.W 0 a (event hS x) := by
  apply Lp.ext
  filter_upwards [event_ae hS (ArealFree.W 0 a x),ArealFree.W_ae 0 a x,
    ArealFree.W_ae 0 a (event hS x),event_ae hS x] with k he ht hu hv
  rw [he,hu,sub_zero,hv]
  by_cases hk : k ∈ S
  · rw [indicator_of_mem hk,indicator_of_mem hk,ht,sub_zero]
  rw [indicator_of_notMem hk,indicator_of_notMem hk,smul_zero]

omit [CompleteSpace E] in
theorem pos_modulate (a : ℝ) (x : Kin E) :
    pos (ArealFree.W 0 a x) = ArealFree.W 0 a (pos x) :=
  event_modulate _ a x

omit [CompleteSpace E] in
theorem event_shift (c a : ℝ) (x : Kin E) :
    event (measurableSet_Ioi (a := c+a)) (shift a x) =
      shift a (event (measurableSet_Ioi (a := c)) x) := by
  apply Lp.ext
  filter_upwards [event_ae (measurableSet_Ioi (a := c+a)) (shift a x),shift_ae a x,
    shift_ae a (event (measurableSet_Ioi (a := c)) x),
    Weyl.shift_ae a (event_ae (measurableSet_Ioi (a := c)) x)] with q he ht hu hv
  rw [he,hu,hv]
  have hm : q ∈ Ioi (c+a) ↔ q-a ∈ Ioi c := by simp [lt_sub_iff_add_lt]
  by_cases h : q ∈ Ioi (c+a)
  · rw [indicator_of_mem h,indicator_of_mem (hm.mp h),ht]
  rw [indicator_of_notMem h,indicator_of_notMem (mt hm.mpr h)]

theorem Q_modulate (c a : ℝ) (x : Kin E) :
    Q (c+a) (ArealFree.W 0 a x) = ArealFree.W 0 a (Q c x) := by
  apply fourier.injective
  rw [Q_apply,LinearIsometryEquiv.apply_symm_apply,fourier_W,neg_zero,ArealFree.W_shift,
    event_shift,fourier_W,neg_zero,ArealFree.W_shift,Q_apply,
    LinearIsometryEquiv.apply_symm_apply]

theorem A_modulate (c a : ℝ) (x : Kin E) :
    A (c+a) (ArealFree.W 0 a x) = ArealFree.W 0 a (A c x) := by
  rw [A_apply,pos_modulate,Q_modulate,pos_modulate,A_apply]

#print axioms event_modulate
#print axioms pos_modulate
#print axioms event_shift
#print axioms Q_modulate
#print axioms A_modulate

end ADM.Gowdy.VolumeCompress
