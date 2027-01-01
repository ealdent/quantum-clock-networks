import SliceMeshGrid
import SliceSignalDecode
import SliceFamilyShear

/-! # A finite measurable postprocessing of the actual shear symbol -/
noncomputable section
namespace ADM.Slice.Mesh
open MeasureTheory Set Shift
open Quantum.TorusAtlas (Atlas)
open Quantum.Motion (Launch)
open Quantum.Motion.Readout (decode decode_spec pointer pointer_cont)
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3900
set_option maxHeartbeats 1500000

variable {s c a T ε p δ t η : ℝ} {u : Atlas s c} {j : Fin 5}
  {γ : ℝ → Quantum.TorusAtlas.State}

/-- Monotonicity on the measuring interval makes the closest-reading decoder
monotone on the entire real line, including inputs outside the signal range. -/
theorem decode_mono {f : ℝ → ℝ} (hT : 0 ≤ T) (hc : ContinuousOn f (Icc (-T) T))
    (hf : StrictMonoOn f (Icc (-T) T)) : Monotone (decode T f) := by
  intro y z hyz
  rcases hyz.eq_or_lt with rfl|h
  · exact le_rfl
  obtain ⟨hy,ha⟩ := decode_spec hT hc y
  obtain ⟨hz,hb⟩ := decode_spec hT hc z
  by_contra! hrev
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) (ha _ hz) 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) (hb _ hy) 2
  rw [sq_abs,sq_abs] at h₁ h₂
  have hlt := hf (abs_le.mp hz) (abs_le.mp hy) hrev
  nlinarith only [h₁,h₂,mul_pos (sub_pos.mpr hlt) (sub_pos.mpr h)]

variable (q : Launch u a j p T ε γ)

/-- The real-valued multiplier at detector time zero. -/
def symbol (_q : Launch u a j p T ε γ) (η : ℝ) : ℝ :=
  Signal.value u a T γ j (Family.cut T η)

theorem symbol_continuous : Continuous (symbol q) :=
  (Signal.value_cont q).comp (Family.cut_smooth q.duration).continuous

theorem shear_ae (ψ : H) :
    ⇑(Family.shear q 0 ψ) =ᵐ[volume] fun η => (symbol q η : ℂ) * ψ η := by
  unfold Family.shear
  filter_upwards [Shift.view_ae 0 _ _ _ ψ] with η h
  rw [h,add_zero]
  rfl

include q in
theorem decode_measurable : Measurable (decode T (pointer u a γ j)) := by
  apply Monotone.measurable
  apply decode_mono q.duration.le (pointer_cont q.segment j)
  intro r hr t ht hrt
  have h := Signal.value_strict q (abs_le.mpr hr) (abs_le.mpr ht) hrt
  rwa [Signal.value_at (abs_le.mpr hr),Signal.value_at (abs_le.mpr ht)] at h

theorem decode_symbol (η : ℝ) :
    decode T (pointer u a γ j) (symbol q η) = Family.cut T η := by
  rw [symbol,Signal.decode_value q,Fiber.clipped_eq (Family.cut_bound q.duration η)]

namespace Grid

variable (g : Grid T δ) (q : Launch u a j p T ε γ)

/-- Finite postprocessing on real outcomes, independent of the unknown time. -/
def report (g : Grid T δ) (_q : Launch u a j p T ε γ) : ℝ → Fin g.n :=
  g.cell ∘ decode T (pointer u a γ j)

theorem report_measurable : Measurable (g.report q) :=
  g.measurable.comp (decode_measurable q)

/-- The outcome label in the line representation. -/
def tag : ℝ → Fin g.n := g.report q ∘ symbol q

theorem tag_factor : g.tag q = g.report q ∘ symbol q := rfl

theorem tag_eq (η : ℝ) : g.tag q η = g.cell (Family.cut T η) := by
  rw [tag,report,Function.comp_apply,Function.comp_apply,decode_symbol q]

theorem tag_measurable : Measurable (g.tag q) :=
  (g.report_measurable q).comp (symbol_continuous q).measurable

theorem tag_error (η : ℝ) : |g.value (g.tag q η) - Family.cut T η| ≤ δ := by
  rw [g.tag_eq]
  exact g.error _ (Family.cut_bound q.duration η)

/-- Stability to an additive error in the measured real shear value. -/
theorem report_error (η y : ℝ) :
    |g.value (g.report q y) - Family.cut T η| ≤
      δ + |y - symbol q η| / (Quantum.Motion.Readout.speed u a j p / 2) := by
  let d := decode T (pointer u a γ j) y
  have he := decode_spec q.duration.le (pointer_cont q.segment j) y
  have hη := Family.cut_bound q.duration η
  have hp := Quantum.Motion.Readout.speed_pos (Signal.radius_pos q) q.clock
  refine (abs_sub_le _ d _).trans (add_le_add (g.error d he.1) ?_)
  rw [le_div_iff₀ (half_pos hp),mul_comm,symbol,Signal.value_at hη]
  exact Quantum.Motion.Readout.decode_bound q.segment (Signal.radius_pos q)
    q.clock q.segment.margin hη y

/-- Inside the working window: one grid width for localization, one for binning. -/
theorem accurate (ht : |t| ≤ T/4) (hd : δ ≤ T/4) (hη : η ∈ Icc (t-δ) (t+δ)) :
    |g.value (g.tag q η) - t| ≤ 2*δ := by
  have hi : |η| ≤ T/2 := abs_le.mpr
    ⟨by linarith [(abs_le.mp ht).1,hη.1],by linarith [(abs_le.mp ht).2,hη.2]⟩
  have he := g.tag_error q η
  rw [Family.cut_eq q.duration hi] at he
  refine (abs_sub_le _ η _).trans ?_
  rw [two_mul]
  exact add_le_add he (abs_le.mpr ⟨by linarith [hη.1],by linarith [hη.2]⟩)

end Grid

#print axioms decode_mono
#print axioms shear_ae
#print axioms decode_measurable
#print axioms Grid.report_measurable
#print axioms Grid.tag_eq
#print axioms Grid.tag_measurable
#print axioms Grid.report_error
#print axioms Grid.accurate
end ADM.Slice.Mesh
