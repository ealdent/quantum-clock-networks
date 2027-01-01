import GowdyVolumeSubtractDerivative
import GowdyVolumeSubtractStrict
import GowdyVolumeSubtractGround

/-! # The clock cone characterizes admissible scalar removal

If the quadratic form is negative on just one wave vector, a product
packet violates the geometric floor in arbitrarily short forward time.
The proof only uses the local mass derivative and the two probability
tails. It works without finite dimensionality. -/
noncomputable section
namespace ADM.Gowdy.VolumeSubtract
open History Filter Set MeasureTheory
open ADM.Quantum.TorusUnitary
open VolumeProp VolumeFlow
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open ArealFourier (tensor fourier tensor_ae)
open ArealWindow

omit [CompleteSpace E] in
private theorem left_tensor (c : ℝ) (f : Weyl.H) (v : E) :
    left c (tensor f v) = tensor (left c f) v := by
  apply Lp.ext
  filter_upwards [event_ae (measurableSet_Iic (a := c)) (tensor f v),tensor_ae f v,
    tensor_ae (left c f) v,event_ae (measurableSet_Iic (a := c)) f] with p h u w hf
  rw [w,left,h,left,hf]
  by_cases hp : p ∈ Iic c
  · rw [indicator_of_mem hp,indicator_of_mem hp,u]
  rw [indicator_of_notMem hp,indicator_of_notMem hp,zero_smul]

private theorem weight_tensor (B : E →L[ℂ] E) (f : Weyl.H) (v : E) (c r : ℝ) :
    weight B c (shift r (fourier (tensor f v))) = (⟪v,B v⟫_ℂ).re * mass (c-r) f := by
  rw [weight,left_shift,lift_shift,LinearIsometryEquiv.inner_map_map,
    ArealFourier.fourier_tensor,left_tensor,lift_tensor,ArealFourier.tensor_inner,
    inner_self_eq_norm_sq_to_K,mass,ArealFourier.fourier_scalar]
  change (((‖left (c-r) (Weyl.fourier f)‖:ℂ)^2) * ⟪v,B v⟫_ℂ).re = _
  rw [← Complex.ofReal_pow,Complex.re_ofReal_mul,mul_comm]

private theorem mass_mono (x : Weyl.H) : Monotone fun c => mass c x := by
  intro c d h
  exact pow_le_pow_left₀ (norm_nonneg _) (event_mono measurableSet_Iic
    measurableSet_Iic (Iic_subset_Iic.mpr h) (fourier x)) 2

omit [CompleteSpace E] in
private theorem times_tensor {z x : Weyl.H} (hz : TimesK z x) (v : E) :
    TimesK (tensor z v) (tensor x v) := by
  filter_upwards [hz,ArealFourier.tensor_ae z v,ArealFourier.tensor_ae x v] with k h h' h''
  rw [h',h'',← h,smul_assoc]

private theorem domain_pair : ∃ z x : Weyl.H, TimesK z x ∧ z ≠ 0 := by
  let x := Weyl.vacuum
  have hx : x ≠ 0 := norm_ne_zero_iff.mp (by rw [Weyl.vacuum_norm]; norm_num)
  have he : run 1 x ≠ x := by
    intro h
    exact run_separates one_ne_zero hx 1 (h.trans (one_smul ℂ x).symm)
  exact ⟨_,_,slab_domain 1 x,smul_ne_zero Complex.I_ne_zero (sub_ne_zero.mpr he)⟩

/-- Positivity on each wave vector follows even from the threshold
inequality imposed separately on sufficiently short time increments. -/
theorem local_positive (A : Model E) {g : ℝ → ℝ} (hg : Continuous g) (a : ℝ)
    (he : ∀ c : ℝ, ∀ x : Kin E, ∀ᶠ h in 𝓝[>] (0:ℝ),
      mass (c + 3/4*((a+h)-a)) (shifted A g a (a+h) x) ≤ mass c x)
    (v : E) : g a * ‖v‖^2 ≤ (⟪v,A.C a v⟫_ℂ).re := by
  by_contra! h
  let B := A.C a - g a • (1 : E →L[ℂ] E)
  let q := (⟪v,B v⟫_ℂ).re
  have hq : q < 0 := by
    unfold q B
    rw [sub_form]
    exact sub_neg.mpr h
  obtain ⟨z,x,hz,hne⟩ := domain_pair
  have hv := times_tensor hz v
  apply hne
  apply mass_constant
  intro c
  have ht : HasDerivAt (fun r => weight B c (shift r (fourier (tensor z v))))
      _ 0 := weight_rate (sub_sa A a (g a)) (VolumeShift.derivative hv) c
  have hn : deriv (fun r => weight B c (shift r (fourier (tensor z v)))) 0 ≤ 0 := by
    refine adjusted_nonpos A hg a hv c ?_
    filter_upwards [he c (tensor x v)] with r hr
    rwa [shifted_mass] at hr
  have hp : Monotone (fun r => weight B c (shift r (fourier (tensor z v)))) := by
    intro r s hrs
    simp only [weight_tensor]
    exact mul_le_mul_of_nonpos_left (mass_mono z (sub_le_sub_left hrs c)) hq.le
  have hd : HasDerivAt (fun r => weight B c (shift r (fourier (tensor z v)))) 0 0 :=
    ht.congr_deriv (ht.deriv.symm.trans (le_antisymm hn hp.deriv_nonneg))
  have hs : HasDerivAt (fun r => mass (c-r) z) 0 0 := by
    simp_rw [weight_tensor] at hd
    change HasDerivAt (fun r => q * mass (c-r) z) 0 0 at hd
    have hl := hd.const_mul q⁻¹
    simp only [← mul_assoc,inv_mul_cancel₀ hq.ne,one_mul,mul_zero] at hl
    exact hl
  have hr := (hasDerivAt_id' c).const_sub c
  have hf := (show HasDerivAt (fun r => mass (c-r) z) 0 (c-c) by simpa using hs).comp c hr
  simpa only [Function.comp_def,sub_sub_cancel,mul_zero,zero_mul] using hf

theorem floor_iff (A : Model E) {g : ℝ → ℝ} (hg : Continuous g) :
    Floor A g ↔ ∀ a v, g a * ‖v‖^2 ≤ (⟪v,A.C a v⟫_ℂ).re := by
  constructor
  · intro h a
    refine local_positive A hg a fun c x => ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact h a (a+r) (le_add_of_nonneg_right (mem_Ioi.mp hr).le) c x
  intro h
  exact (show Cut A from ⟨g,hg,h⟩).floor

theorem floor_iff_ground [Nontrivial E] (A : Model E) {g : ℝ → ℝ} (hg : Continuous g) :
    Floor A g ↔ ∀ a, g a ≤ ground A a := by
  rw [floor_iff A hg]
  exact forall_congr' fun a => (le_ground A a (g a)).symm

theorem overshoot [Nontrivial E] (A : Model E) {g : ℝ → ℝ} (hg : Continuous g) {a : ℝ}
    (ha : ground A a < g a) :
    ∃ c : ℝ, ∃ x : Kin E, ∃ᶠ h in 𝓝[>] (0:ℝ),
      mass c x < mass (c + 3/4*((a+h)-a)) (shifted A g a (a+h) x) := by
  by_contra! hn
  apply ha.not_ge
  refine (le_ground A a _).mpr (local_positive A hg a fun c x => ?_)
  simpa only [not_frequently,not_lt] using hn c x

#print axioms local_positive
#print axioms floor_iff
#print axioms floor_iff_ground
#print axioms overshoot

end ADM.Gowdy.VolumeSubtract
