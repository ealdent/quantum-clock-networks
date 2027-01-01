import GowdyVolumeFlowLift

/-! # A positive radiation weight on a half-line decreases under right shifts -/
noncomputable section
namespace ADM.Gowdy.VolumeFlow
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory ArealWindow Set
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def left (c : ℝ) : Kin E →L[ℂ] Kin E := event (measurableSet_Iic (a := c))

theorem left_shift (c h : ℝ) (x : Kin E) :
    left c (shift h x) = shift h (left (c-h) x) := by
  apply Lp.ext
  filter_upwards [event_ae (measurableSet_Iic (a := c)) (shift h x),
    shift_ae h x,shift_ae h (left (c-h) x),
    (measurePreserving_sub_right volume h).quasiMeasurePreserving.ae
      (event_ae (measurableSet_Iic (a := c-h)) x)] with r hv hx hy hz
  unfold left at hy ⊢
  rw [hv,hy,hz]
  by_cases hr : r ≤ c
  · rw [indicator_of_mem (mem_Iic.mpr hr),indicator_of_mem (mem_Iic.mpr
      (sub_le_sub_right hr h)),hx]
  · rw [indicator_of_notMem (show r ∉ Iic c from hr),
      indicator_of_notMem (show r-h ∉ Iic (c-h) from
        (sub_lt_sub_right (not_le.mp hr) h).not_ge)]

variable (C : E →L[ℂ] E)

def weight (c : ℝ) (x : Kin E) : ℝ := (⟪left c x,Lift C (left c x)⟫_ℂ).re

theorem weight_integral (c : ℝ) (x : Kin E) :
    weight C c x = ∫ r, (⟪left c x r,Lift C (left c x) r⟫_ℂ).re := by
  rw [weight,L2.inner_def]
  exact (integral_re (𝕜 := ℂ) (L2.integrable_inner (𝕜 := ℂ) (left c x) (Lift C (left c x)))).symm

theorem weight_mono (hc : ∀ v, 0 ≤ (⟪v,C v⟫_ℂ).re) (x : Kin E) :
    Monotone (fun c => weight C c x) := by
  intro a b hab
  change weight C a x ≤ weight C b x
  rw [weight_integral,weight_integral]
  refine integral_mono_ae (L2.integrable_inner (𝕜 := ℂ) (left a x) (Lift C (left a x))).re
    (L2.integrable_inner (𝕜 := ℂ) (left b x) (Lift C (left b x))).re ?_
  filter_upwards [lift_ae C (left a x),lift_ae C (left b x),
    event_ae (measurableSet_Iic (a := a)) x,event_ae (measurableSet_Iic (a := b)) x]
    with r ha hb h₁ h₂
  simp only [ha,hb]
  unfold left
  rw [h₁,h₂]
  by_cases hr : r ≤ a
  · rw [indicator_of_mem (mem_Iic.mpr hr),indicator_of_mem (mem_Iic.mpr (hr.trans hab))]
  · rw [indicator_of_notMem (show r ∉ Iic a from hr),inner_zero_left,Complex.zero_re]
    exact hc _

theorem weight_antitone (hc : ∀ v, 0 ≤ (⟪v,C v⟫_ℂ).re) (c : ℝ) (x : Kin E) :
    Antitone (fun h => weight C c (shift h x)) := by
  have h (r : ℝ) : weight C c (shift r x) = weight C (c-r) x := by
    unfold weight
    rw [left_shift,lift_shift,LinearIsometryEquiv.inner_map_map]
  exact fun a b hab => by
    change weight C c (shift b x) ≤ weight C c (shift a x)
    rw [h,h]
    exact weight_mono C hc x (sub_le_sub_left hab c)

#print axioms left_shift
#print axioms weight_integral
#print axioms weight_mono
#print axioms weight_antitone

end ADM.Gowdy.VolumeFlow
