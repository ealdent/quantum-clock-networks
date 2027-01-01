import SliceSignalOperator

/-! # Exact operator calibration of the normalized shear pointer -/
noncomputable section
namespace ADM.Slice.Signal
open Filter Set Pair
open scoped Topology InnerProductSpace
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.TorusAtlas.Homogeneous (reading signal scaleSquared scale_exact reading_exact
  initialSpeed line_eq spatial_eq)
open Quantum.Motion (Launch)
open Quantum.Motion.Readout (pointer speed speed_pos)
open Quantum.TorusModuli (basis matrix)
open TorusSpace (R eval avg avg_one)
open Fiber (clipped clipped_eq clipped_mem covSignal cov_cont cov_bound segment_field segment_block)
set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1600000

variable {s c a T ε p r t : ℝ} {u : Atlas s c} {j : Fin 5}
  {γ : ℝ → Quantum.TorusAtlas.State}

open Shift (H realSymbol translated multiplier)
open scoped BoundedContinuousFunction

theorem value_cont (q : Launch u a j p T ε γ) : Continuous (value u a T γ j) :=
  (Quantum.Motion.Readout.pointer_cont q.segment j).comp_continuous (Fiber.clipped_continuous T)
    (clipped_mem q.segment.time)

theorem value_bound (q : Launch u a j p T ε γ) :
    ∃ C : ℝ, ∀ r, |value u a T γ j r| ≤ C := ⟨_,value_abs q⟩

/-- The same pointer for every gauge and every spatial sampling point. -/
def display (q : Launch u a j p T ε γ) (t : ℝ) : Op H :=
  Shift.view t (value u a T γ j) (value_cont q) (value_bound q)

theorem display_self (q : Launch u a j p T ε γ) (t : ℝ) : IsSelfAdjoint (display q t) :=
  Shift.view_selfAdjoint _ _ _ _

theorem display_norm (q : Launch u a j p T ε γ) (t : ℝ) : ‖display q t‖ ≤ 1/4 := by
  rw [display, Shift.view_eq]
  exact Shift.meter_norm_le _ _ _ (fun r => value_abs q (r+t))

theorem display_commute (q : Launch u a j p T ε γ) (r t : ℝ) :
    Commute (display q r) (display q t) := Shift.view_commute _ _ _ _ _ _ _ _

theorem inverse_cont (s T : ℝ) : Continuous (fun r => (size s T r)⁻¹) :=
  (Real.continuous_exp.comp (continuous_const.mul
    (continuous_const.add (Fiber.clipped_continuous T)))).inv₀ fun _ => (Real.exp_pos _).ne'

theorem inverse_bound (s : ℝ) (hT : 0 ≤ T) :
    ∃ C : ℝ, ∀ r, |(size s T r)⁻¹| ≤ C := by
  refine clip_bound hT (inverse_cont s T) fun r => ?_
  rw [size, size, clipped_eq (abs_le.mpr (clipped_mem hT r))]

def reciprocal (s : ℝ) (hT : 0 ≤ T) (t : ℝ) : Op H :=
  Shift.view t (fun r => (size s T r)⁻¹) (inverse_cont s T) (inverse_bound s hT)

theorem inverse_third (q : Launch u a j p T ε γ) (b : Gauge u) (x : X) (t : ℝ) :
    reciprocal s q.segment.time t * combine q b x third t = 1 := by
  rw [reciprocal, combine, Shift.view_multiplier, Shift.view_multiplier, ← map_mul,
    ← map_one multiplier]
  apply congrArg multiplier
  apply BoundedContinuousFunction.ext
  intro η
  simp only [BoundedContinuousFunction.mul_apply,
    Shift.translated_apply, Shift.realSymbol_apply, mix_third q, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (show size s T (η+t) ≠ 0 from (Real.exp_pos _).ne'),Complex.ofReal_one]
  rfl

theorem display_equation (q : Launch u a j p T ε γ) (b : Gauge u) (x : X) (t : ℝ) :
    combine q b x third t * display q t = combine q b x (weight a j) t := by
  simp only [display, combine, Shift.view_multiplier, ← map_mul]
  apply congrArg multiplier
  apply BoundedContinuousFunction.ext
  intro η
  simp only [BoundedContinuousFunction.mul_apply, Shift.translated_apply, Shift.realSymbol_apply,
    mix_third q, mix_weight q, Complex.ofReal_mul]

theorem display_ratio (q : Launch u a j p T ε γ) (b : Gauge u) (x : X) (t : ℝ) :
    display q t = reciprocal s q.segment.time t * combine q b x (weight a j) t := by
  rw [← display_equation q, ← mul_assoc, inverse_third, one_mul]

/-- The ratio already lies in the pointwise double commutant. The
bounded inverse is used only for cancellation. -/
theorem display_local (q : Launch u a j p T ε γ) (b : Gauge u) (x : X) (t : ℝ) :
    LocalRead (jointReads (segment_field b (segment q) x) (segment_block b (segment q) x))
      t (fun _ => display q t) := by
  intro y hy B hB
  have hn := combine_local q b x (weight a j) t y hy B hB
  have hd := combine_local q b x third t y hy B hB
  have h : combine q b x third t * (display q t * B) =
      combine q b x third t * (B * display q t) := by
    rw [← mul_assoc, display_equation, hn.eq, ← mul_assoc, hd.eq,
      mul_assoc B, display_equation]
  have he := congrArg (fun z => reciprocal s q.segment.time t * z) h
  simpa only [← mul_assoc, inverse_third, one_mul] using he

theorem display_fits (q : Launch u a j p T ε γ) (b : Gauge u) (x : X) (ht : |t| ≤ T) :
    Fits (segment_field b (segment q) x) (segment_block b (segment q) x) t (display q t) :=
  ⟨Fiber.segment_onBox b (segment q) x t, ⟨_,Fiber.segment_graphLaw b (segment q) x ht⟩,
    Fiber.realized_constant (display_local q b x t)⟩

theorem display_gap (q : Launch u a j p T ε γ) (hr : |r| ≤ T) (ht : |t| ≤ T) :
    Quantum.Motion.Readout.speed u a j p * |t-r| ≤ ‖display q t - display q r‖ := by
  have h := Quantum.Motion.Readout.separated (radius_pos q) q.clock q.segment.margin ht hr
  rw [← value_at ht, ← value_at hr] at h
  exact h.trans (view_lower _ _ _ r t)

#print axioms display_norm
#print axioms inverse_third
#print axioms display_ratio
#print axioms display_local
#print axioms display_fits
#print axioms display_gap

end ADM.Slice.Signal
