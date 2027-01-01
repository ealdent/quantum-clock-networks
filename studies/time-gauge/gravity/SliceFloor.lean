import SliceFreeze
import SliceQuietOrbit

/-! # Thresholds for the numerical range and reversal of the clock -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace GroupLaw
open MeasureTheory Pair
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {U : ℝ → Op E} {W R Y : Op E} {c δ r t a b : ℝ} {x y : E}

omit [CompleteSpace E] in
theorem expectation (hu : GroupLaw U) (x : ↥(domain U)) :
    -(⟪U 0 x.val,velocity U x⟫_ℂ).im = (⟪x.val,energy U x⟫_ℂ).re := by
  rw [hu.zero,ContinuousLinearMap.one_apply,velocity_eq,inner_smul_right]
  simp [Complex.mul_im]

omit [CompleteSpace E] in
theorem lower_iff (hu : GroupLaw U) : Lower U c ↔ ∀ e, Attains U 0 e → c ≤ e := by
  constructor
  · rintro hl e ⟨x,w,hx,hd,rfl⟩
    let y : ↥(domain U) := ⟨x,⟨w,hd⟩⟩
    have hw : w = velocity U y := hd.unique (domain_deriv y)
    rw [hw]
    change c ≤ -(⟪U 0 y.val,velocity U y⟫_ℂ).im
    rw [hu.expectation y]
    simpa only [show ‖y.val‖ = 1 from hx,one_pow,mul_one] using hl y
  intro h x
  by_cases hx : ‖x.val‖ = 0
  · rw [norm_eq_zero.mp hx,inner_zero_left]
    simp
  have he := h ((⟪x.val,energy U x⟫_ℂ).re / ‖x.val‖^2)
    (Attains.scale hx (domain_deriv x) (by
      change -(⟪U 0 x.val,velocity U x⟫_ℂ).im = _
      rw [hu.expectation,div_mul_cancel₀ _ (pow_ne_zero _ hx)]))
  exact (le_div_iff₀ (sq_pos_of_ne_zero hx)).mp he

omit [CompleteSpace E] in
theorem reversed (hu : GroupLaw U) : GroupLaw (fun s => U (-s)) where
  joint := hu.joint.comp (continuous_fst.neg.prodMk continuous_snd)
  zero := by simpa only [neg_zero] using hu.zero
  add s t := by rw [neg_add,hu.add]
  inner s := hu.inner (-s)

omit [CompleteSpace E] in
theorem attain_reverse {e : ℝ} (h : Attains U 0 e) :
    Attains (fun s => U (-s)) 0 (-e) := by
  obtain ⟨x,w,hx,hd,he⟩ := h
  refine ⟨x,-w,hx,?_,?_⟩
  · have hd' : HasDerivAt (fun s => U s x) w (-0) := by simpa
    simpa only [Function.comp_def,neg_one_smul] using
      (hd'.scomp (h:=fun s => -s) (0:ℝ) (hasDerivAt_id' (0:ℝ)).neg)
  · change -(⟪U (-0) x,-w⟫_ℂ).im = -e
    rw [neg_zero,inner_neg_right,Complex.neg_im,he]

theorem quiet_reverse (hu : GroupLaw U) (hy : IsSelfAdjoint Y) (hq : Quiet U Y Y) :
    Quiet (fun s => U (-s)) Y Y := by
  have h := hu.orbits hy
  unfold Quiet at hq ⊢
  refine hq.congr' (Eventually.of_forall fun s => ?_)
  have he := h.defect_difference hu s 0
  simp only [zero_sub,neg_zero,hu.zero,one_mul,mul_one,defect] at he
  rw [norm_sub_rev (_ * Y) (Y * _)] at he
  exact congrArg (fun x : ℝ => x / s) ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he).symm
#print axioms expectation
#print axioms lower_iff
#print axioms reversed
#print axioms attain_reverse
#print axioms quiet_reverse

end GroupLaw

end ADM.Slice
