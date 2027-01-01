import SliceTangentOrbit
import SliceHardyCompression

/-! # A positive energy compression cannot reproduce the geometric tangent -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Hardy
open Pair Shift MeasureTheory
open scoped BoundedContinuousFunction InnerProduct
variable {t r e : ℝ} {A B : Op H} {f : ℝ → ℝ} {hf : Continuous f}
  {hb : ∃ C : ℝ, ∀ r, |f r| ≤ C}


/-- No comparison law is required at the second time. -/
def Loss (F : ℝ → X → Op Space) (t : ℝ) (x : X) :=
  ∃ c : ℝ, 0 < c ∧ ∀ W : ℝ → X → Op Space, W t = F t →
    Dense {y : X | ∀ᶠ s in 𝓝 t, Commute (W t y) (W s x)} →
      ∀ᶠ s in 𝓝[≠] t, c * |s-t| < ‖F s x - W s x‖

theorem Loss.excludes {F : ℝ → X → Op Space} {x : X}
    (h : Loss F t x) : ¬ Dense {y : X | ∀ᶠ s in 𝓝 t, Commute (F t y) (F s x)} := by
  intro hd
  obtain ⟨c,hc,hl⟩ := h
  obtain ⟨s,hs⟩ := (hl F rfl hd).exists
  rw [sub_self,norm_zero] at hs
  exact (mul_nonneg hc.le (abs_nonneg _)).not_gt hs

theorem view_faithful {a b : ℝ}
    (h : compress embed (Shift.view a f hf hb) = compress embed (Shift.view b f hf hb)) :
    Shift.view a f hf hb = Shift.view b f hf hb := by
  rw [Shift.view_multiplier,Shift.view_multiplier] at h ⊢
  exact multiplier_faithful h

theorem loss {x : X} (F : ℝ → X → Op H) (ht : ContinuousAt (F t) x)
    (hd : DifferentiableAt ℝ (fun s => F s x) t)
    (he : ∀ᶠ s in 𝓝 t, F s x = Shift.view s f hf hb)
    {a b : ℝ} (hn : Shift.view a f hf hb ≠ Shift.view b f hf hb) :
    Loss (fun s y => compress embed (F s y)) t x := by
  have hn' : compress embed (Shift.view a f hf hb) ≠ compress embed (Shift.view b f hf hb) :=
    fun h => hn (view_faithful h)
  exact (view_orbit f hf hb).tangent_loss (F := fun s y => compress embed (F s y)) (x := x) group miss hn'
    ((compress embed).continuous.continuousAt.comp (f := F t) ht)
    (he.mono fun _ h => congrArg (compress embed) h)
    (compress_deriv embed hd.hasDerivAt).differentiableAt

#print axioms Loss.excludes
#print axioms view_faithful
#print axioms loss

end Hardy

end ADM.Slice
