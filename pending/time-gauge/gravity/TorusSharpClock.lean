import TorusSharpClockBound

/-! # Physical forces for the nonlinear continuum clock, in arbitrary shear directions -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open Filter Set MeasureTheory
open scoped Topology ContDiff
open TorusAtlas (Atlas Coord weaken weaken_apply shearUnit)
open TorusAtlas.Clip (Window Labels Slots data data_mem data_cont rawQ rawP rawQ_cont rawP_cont
  time time_cont time_mem compactSet compact mem_compactSet single)
open AntiWick.Infinite.Packet.Chart (rawQ_scale rawP_scale)
open Osgood (Detector TimeContinuous axis clockK rawDirection raw_axis rawState
  clipSingle single_clip_smooth shearX shearP)
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1300000

variable {a c s : ℝ} {u : Atlas s c}

open Clock (response response_cap response_cont response_time clock_deriv)

/-- The constant depends only on the clipping window and the shear width.
The estimate retains the actual frame unit, whose square is ℏ. -/
theorem clock_force_uniform (ρ : TorusQuantum.Width) (w : Window u a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (β : ScaleTT.Frame) (m : ℝ) (i : Fin 5) (v : ℂ),
      ∃ B : ℝ → Detector, TimeContinuous B ∧
        (∀ t : ℝ, SlotDeriv i v ((clockK β ρ w t).dilate m) (B t)) ∧
        ∀ t : ℝ, (B t).cap = C * |β.unit*m| * ‖v‖ := by
  obtain ⟨C,hC,hc⟩ := response_cap ρ w
  refine ⟨C,hC,?_⟩
  intro β m i v
  let d := β.unit*m
  let b (t : ℝ) (z : Labels) := response β ρ w i (d • v) t (d • z)
  have hm (t : ℝ) : Measurable (b t) := by
    letI := AntiWick.Infinite.allMode_countable
    have hz : Continuous (fun z : Labels => d • z) := continuous_const.smul continuous_id
    exact ((response_cont β ρ w i (d • v) t).comp hz).measurable
  have hb (t : ℝ) (z : Labels) : |b t z| ≤ C * |d| * ‖v‖ := by
    have h := hc β i (d • v) t (d • z)
    rwa [norm_smul,Real.norm_eq_abs,← mul_assoc] at h
  let B (t : ℝ) : Detector :=
    { value := b t
      measurable := hm t
      cap := C * |d| * ‖v‖
      bounded := hb t
      invariant := slot_invariant (A:=(clockK β ρ w t).dilate m) (i:=i) (a:=v)
        (b:=b t) (clock_deriv β ρ w m i v t) }
  refine ⟨B,?_,clock_deriv β ρ w m i v,fun _ => rfl⟩
  intro t ε he
  filter_upwards [response_time β ρ w i (d • v) t he] with r hr z
  exact hr (d • z)

/-- The same operator-norm estimate holds for any detector presentation of this force. -/
theorem clock_force_operator (ρ : TorusQuantum.Width) (w : Window u a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (β : ScaleTT.Frame) (m : ℝ) (i : Fin 5) (v : ℂ) (t : ℝ)
      (A : Detector), SlotDeriv i v ((clockK β ρ w t).dilate m) A →
      ‖A.act‖ ≤ C * |β.unit*m| * ‖v‖ := by
  obtain ⟨C,hC,hc⟩ := clock_force_uniform ρ w
  refine ⟨C,hC,?_⟩
  intro β m i v t A ha
  obtain ⟨B,_,hd,hb⟩ := hc β m i v
  rw [ha.unique_act (hd t),← hb t]
  exact AntiWick.Infinite.physical_norm _ _ _ _

theorem clock_force_bound (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℝ) (i : Fin 5) (v : ℂ),
      ∃ B : ℝ → Detector, TimeContinuous B ∧
        (∀ t : ℝ, SlotDeriv i v ((clockK β ρ w t).dilate m) (B t)) ∧
        ∀ t z, |(B t).value z| ≤ C * |m| * ‖v‖ := by
  obtain ⟨C,hC,hc⟩ := clock_force_uniform ρ w
  refine ⟨C*|β.unit|,by positivity,?_⟩
  intro m i v
  obtain ⟨B,ht,hd,hb⟩ := hc β m i v
  refine ⟨B,ht,hd,fun t z => ((B t).bounded z).trans_eq ?_⟩
  rw [hb,abs_mul,← mul_assoc]

theorem clock_force (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (m : ℝ) (i : Fin 5) (v : ℂ) :
    ∃ B : ℝ → Detector, TimeContinuous B ∧
      ∀ t : ℝ, SlotDeriv i v ((clockK β ρ w t).dilate m) (B t) := by
  obtain ⟨_,_,hc⟩ := clock_force_uniform ρ w
  obtain ⟨B,ht,hd,_⟩ := hc β m i v
  exact ⟨B,ht,hd⟩

#print axioms clock_force_uniform
#print axioms clock_force_operator
#print axioms clock_force_bound
#print axioms clock_force

end ADM.Quantum.Sharp.Free
