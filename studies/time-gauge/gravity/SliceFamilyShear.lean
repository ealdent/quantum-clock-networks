import SliceFamilyBorn

/-! # Removing the scale contribution by a spatial metric ratio -/
noncomputable section
namespace ADM.Slice.Family
open Filter Set
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1300000
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.Motion (Launch)
open Signal (segment ruler mix rate)
open Pair Shift
open scoped BoundedContinuousFunction

variable {s c a T ε p t r : ℝ} {u : Atlas s c} {j : Fin 5} {γ : ℝ → Quantum.TorusAtlas.State}
variable (q : Launch u a j p T ε γ) (b : Gauge u)

open Signal (size value third)
open scoped InnerProductSpace

private theorem size_cont (s T : ℝ) : Continuous (size s T) :=
  Real.continuous_exp.comp (continuous_const.mul (continuous_const.add (Fiber.clipped_continuous T)))

private theorem size_bound (s : ℝ) (hT : 0 < T) :
    ∃ C : ℝ, ∀ r, |size s T r| ≤ C := by
  refine Signal.clip_bound hT.le (size_cont s T) fun r => ?_
  rw [size,size,Fiber.clipped_eq (abs_le.mpr (Fiber.clipped_mem hT.le r))]

private theorem comp_bound {f : ℝ → ℝ} (T : ℝ) (h : ∃ C : ℝ, ∀ r, |f r| ≤ C) :
    ∃ C : ℝ, ∀ r, |(f ∘ cut T) r| ≤ C :=
  ⟨h.choose, fun r => h.choose_spec (cut T r)⟩

def spatialTrace (s : ℝ) (hT : 0 < T) (t : ℝ) : Op H :=
  Shift.view t (size s T ∘ cut T) ((size_cont s T).comp (cut_smooth hT).continuous)
    (comp_bound T (size_bound s hT))

def reciprocal (s : ℝ) (hT : 0 < T) (t : ℝ) : Op H :=
  Shift.view t ((fun r => (size s T r)⁻¹) ∘ cut T)
    ((Signal.inverse_cont s T).comp (cut_smooth hT).continuous)
    (comp_bound T (Signal.inverse_bound s hT.le))

/-- Uniformly bounded normalized shear, independent of the gauge. -/
def shear (t : ℝ) : Op H :=
  Shift.view t (value u a T γ j ∘ cut T) ((Signal.value_cont q).comp
    (cut_smooth q.duration).continuous) (comp_bound T (Signal.value_bound q))

theorem shear_self (t : ℝ) : IsSelfAdjoint (shear q t) :=
  Shift.view_selfAdjoint _ _ _ _

theorem shear_norm (t : ℝ) : ‖shear q t‖ ≤ 1/4 := by
  rw [shear,Shift.view_eq]
  exact meter_norm_le _ _ _ (fun r => Signal.value_abs q (cut T (r+t)))

theorem trace_eq (ht : |t| ≤ T/2) (x : X) :
    spatialTrace s q.duration t = ∑ i : I, ∑ k : I, third i k •
      tensor b (segment q) q.duration t x (some i) (some k) := by
  simp only [spatialTrace,tensor_view b (segment q) q.duration ht,Shift.view_multiplier,
    ← Complex.coe_smul,← map_smul,← map_sum]
  apply congrArg multiplier
  apply BoundedContinuousFunction.ext
  intro η
  simp [translated_apply,realSymbol_apply,← Signal.mix_third q b x,mix,cov,
    BoundedContinuousFunction.sum_apply,BoundedContinuousFunction.smul_apply]

theorem trace_left (s : ℝ) (hT : 0 < T) (t : ℝ) :
    reciprocal s hT t * spatialTrace s hT t = 1 := by
  rw [reciprocal,spatialTrace,Shift.view_multiplier,Shift.view_multiplier,← map_mul,
    ← map_one multiplier]
  apply congrArg multiplier
  apply BoundedContinuousFunction.ext
  intro η
  simp only [BoundedContinuousFunction.mul_apply,translated_apply,realSymbol_apply,
    Function.comp_apply,← Complex.ofReal_mul,
    inv_mul_cancel₀ (show size s T (cut T (η+t)) ≠ 0 from (Real.exp_pos _).ne'),Complex.ofReal_one]
  rfl

theorem shear_equation (t : ℝ) :
    spatialTrace s q.duration t * shear q t = clock q b t - spatialTrace s q.duration t := by
  simp only [spatialTrace,shear,clock,Shift.view_multiplier,← map_mul,← map_sub]
  apply congrArg multiplier
  apply BoundedContinuousFunction.ext
  intro η
  simp [translated_apply,realSymbol_apply,clockSymbol,mul_add]

theorem shear_ratio (t : ℝ) :
    shear q t = reciprocal s q.duration t * (clock q b t - spatialTrace s q.duration t) := by
  rw [← shear_equation q b,← mul_assoc,trace_left,one_mul]

theorem shear_fits (ht : |t| ≤ T/2) :
    Fits (spacetime b (segment q) q.duration) (tensor b (segment q) q.duration) t
      (shear q t) := by
  refine ⟨spacetime_inverse _ _ _ _,⟨_,spacetime_graph _ _ _ (parameter q.duration 0) _⟩,
    Fiber.realized_constant ?_⟩
  intro x _ B h
  have hs (C : Tensor ℝ) : Commute (∑ i : I, ∑ k : I, C i k •
      tensor b (segment q) q.duration t x (some i) (some k)) B :=
    Commute.sum_left _ _ _ fun i _ => Commute.sum_left _ _ _ fun k _ =>
      (h (.inr (some i,some k))).smul_left (C i k)
  have hd : Commute (spatialTrace s q.duration t) B := (trace_eq q b ht x).symm ▸ hs third
  have hc : Commute (clock q b t) B := (clock_eq q b ht x).symm ▸ hs (ruler a j)
  have he : spatialTrace s q.duration t * (shear q t * B) =
      spatialTrace s q.duration t * (B * shear q t) := by
    rw [← mul_assoc,shear_equation q b,(hc.sub_left hd).eq,← mul_assoc,hd.eq,
      mul_assoc B,shear_equation q b]
  have hr := congrArg (fun z => reciprocal s q.duration t * z) he
  simpa only [← mul_assoc,trace_left,one_mul] using hr

theorem shear_rate {ψ : H} (hn : ‖ψ‖ = 1) (hψ : Supported (center T) ψ)
    (hr : |r| ≤ T/4) (ht : |t| ≤ T/4) (hrt : r ≤ t) :
    Quantum.Motion.Readout.speed u a j p * (t-r) ≤ (⟪ψ, shear q t ψ⟫_ℂ).re - (⟪ψ, shear q r ψ⟫_ℂ).re := by
  have hl (η : ℝ) (hη : η ∈ center T) :
      Quantum.Motion.Readout.speed u a j p * (t-r) ≤ (value u a T γ j ∘ cut T) (η+t) - (value u a T γ j ∘ cut T) (η+r) := by
    have he (z : ℝ) (hz : |z| ≤ T/4) : |η+z| ≤ T/2 :=
      (abs_add_le η z).trans (by linarith only [abs_le.mpr hη,hz,q.duration])
    rw [Function.comp_apply,Function.comp_apply,cut_eq q.duration (he t ht),
      cut_eq q.duration (he r hr)]
    have h := Signal.value_rate q ((he r hr).trans (half_le_self q.duration.le))
      ((he t ht).trans (half_le_self q.duration.le)) (add_le_add_left hrt η)
    simpa only [add_sub_add_left_eq_sub] using h
  simpa only [hn,one_pow,mul_one] using expectation_bound _
    ((Signal.value_cont q).comp (cut_smooth q.duration).continuous)
    (comp_bound T (Signal.value_bound q)) hψ hl

#print axioms trace_eq
#print axioms trace_left
#print axioms shear_norm
#print axioms shear_equation
#print axioms shear_ratio
#print axioms shear_fits
#print axioms shear_rate

end ADM.Slice.Family
