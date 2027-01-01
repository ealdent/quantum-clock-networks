import TorusSharpMeterLimit

/-! # One finite decoder per semiclassical scale -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open AntiWick (Fock)
open AntiWick.Infinite (neutral physical_selfAdjoint)
open Osgood (Detector)
open NormalField (Op)
variable {a b k h : ℝ} {i : Fin 5}
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window Labels)
open Osgood (axis TimeContinuous measureOp clockK clock_regular atPlanck packetState)
open Motion (Input label)
open Motion.Moving (Segment)
open TorusUnitary (Path)
variable {c s T ε t : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a}
  {x y : ↥neutral}

open AntiWick.Infinite.Packet (Localized Initialized)
open Motion.Moving (Corresponds)
open Osgood (UniformZero Propagates)
variable {ψ : ℝ → ↥neutral} {γ : ℝ → Input} {F : ℝ → Detector}

abbrev Device := ∀ h : ℝ, 0 < h → ↥neutral →L[ℂ] ↥neutral
abbrev State := ℝ → ℝ → ↥neutral

/-- Single prescribed instrument per h, uniformly over a compact time segment. -/
def Reports (T : ℝ) (S : Device) (X : State) (f : ℝ → ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ hh : 0 < h, ∀ t, |t| ≤ T →
    ‖S h hh (X h t) - (f t:ℂ) • X h t‖ < ε

variable {S : Device}

theorem reports_of_meter (hp : Propagates T β ρ w F (label β ρ γ) ψ)
    {f : ℝ → ℝ} (A : Detector) (ha : Continuous A.value)
    (he : ∀ t, |t| ≤ T → A.value (label β ρ γ t) = f t)
    (r : ℝ → ℝ) (hr : Tendsto r (𝓝[>] 0) (𝓝 0))
    (hb : ∀ h, ∀ hh : 0 < h, ‖S h hh - (A.dilate (Real.sqrt h)).act‖ ≤ r h) :
    Reports T S (packetState β ρ w ψ) f := by
  intro δ hδ
  filter_upwards [hr.eventually (gt_mem_nhds (half_pos hδ)),hp.2.2.2.1 A ha _ (half_pos hδ)]
    with h hr' he'
  intro hh t ht
  let v := packetState β ρ w ψ h t
  let B := (A.dilate (Real.sqrt h)).act
  have hb' := ((S h hh - B).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (hb h hh) (norm_nonneg v))
  rw [ContinuousLinearMap.sub_apply,show ‖v‖ = 1 from hp.1 h hh t,mul_one] at hb'
  have hl := lt_of_abs_lt (he' t ht)
  rw [he t ht] at hl
  exact (norm_sub_le_norm_sub_add_norm_sub _ (B v) _).trans_lt
    (add_lt_of_lt_sub_left (by linarith only [hb',show r h < δ/2 from hr',hl]))

theorem kq_zero (ρ : TorusQuantum.Width) :
    Tendsto (positionScale ρ) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous (positionScale ρ) := by unfold positionScale; fun_prop
  simpa [positionScale] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))

theorem kp_zero (ρ : TorusQuantum.Width) :
    Tendsto (momentumScale ρ) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous (momentumScale ρ) := by unfold momentumScale; fun_prop
  simpa [momentumScale] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))

#print axioms reports_of_meter
#print axioms kq_zero
#print axioms kp_zero

end ADM.Quantum.Sharp.Free
