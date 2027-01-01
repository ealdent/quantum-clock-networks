import TorusBoundaryOrbit
import TorusBoundaryWinding
import TorusRayLimit

/-! # Continuous actions of the tilted saturated profiles -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Boundary
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site idx)
open AntiWick.Infinite.Signal (third third_cont inject inject_derivative inject_origin third_of_force)
open TensorForm (Index)
open LatticeAtlas (Sequence envelope loss lighter site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {d : State} {u : Atlas s c}
variable {S : Finset Site}

open Saturation (profile profile_mem)
variable {r t : ℝ}

def action (ha : Window u a) (r t : ℝ) (k : Site) (U V : Site → ℝ) (θ : ℝ) : ℝ :=
  ∫ v in r..t, u.H (profile ha.pos U V (orbitAxis k θ) v)

theorem turn_slots (a : ℝ) (k : Site) (U : Site → ℝ) :
    Continuous (fun θ : ℝ =>
      ((fun _ => a/2,fun i => (a/2 * U i) • orbitAxis k θ i) : Slots)) := by
  refine continuous_const.prodMk (continuous_pi fun i => ?_)
  exact continuous_const.smul ((continuous_apply i).comp (orbit_cont k))

theorem turn_cont (ha : Window u a) (k : Site) (U V : Site → ℝ) :
    Continuous (fun y : ℝ × ℝ =>
      u.H (profile ha.pos U V (orbitAxis k y.1) (time s a y.2))) := by
  let f := fun y : ℝ × ℝ => profile ha.pos U V (orbitAxis k y.1) (time s a y.2)
  have he : ∀ y, weaken (f y) ∈ compactSet s a :=
    fun _ => mem_compactSet (profile_mem ha.pos U V _ (time_mem ha.pos _ _))
  apply ha.cont.comp_continuous (f:=fun y => weaken (f y)) _ he
  refine norm_continuous he ?_
  exact ((time_cont s a).comp continuous_snd).prodMk
    ((((check_cont ha.pos).comp (turn_slots a k U)).comp continuous_fst).prodMk
      (((check_cont ha.pos).comp (turn_slots a k V)).comp continuous_fst))

theorem action_cont (ha : Window u a) (hr : r ≤ t) (hc : ∀ v ∈ Icc r t, |v-s| ≤ a)
    (k : Site) (U V : Site → ℝ) : Continuous (action ha r t k U V) := by
  let f := fun θ v : ℝ => u.H (profile ha.pos U V (orbitAxis k θ) (time s a v))
  have he : action ha r t k U V = fun θ => ∫ v in r..t, f θ v := by
    funext θ
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le hr] at hv
    simp only [f,time_eq (hc v hv)]
  rw [he]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f:=f) (turn_cont ha k U V) continuous_const

theorem action_constant (b : ScaleTT.Frame) (ρ : TorusQuantum.Width) (ha : Window u a)
    (hr : r ≤ t) (hc : ∀ v ∈ Icc r t, |v-s| ≤ a)
    (k : Site) (U V : Site → ℝ) (hu : ∀ i, (U i)^2 = 1) (hv : ∀ i, (V i)^2 = 1)
    {κ : ℝ} (hk : κ ≠ 0) {z : ℂ} (hh : ∀ x, (continuum b ρ ha).U κ r t x = z • x)
    (θ : ℝ) : action ha r t k U V θ = action ha r t k U V 0 := by
  refine action_locked (f:=action ha r t k U V) (action_cont ha hr hc k U V) hk (z:=z) ?_ θ
  intro v
  obtain ⟨w,hw,he⟩ := Saturation.saturates b ρ ha U V (orbitAxis k v) hu hv (orbit_unit k v)
  have hf : Continuous (profile ha.pos U V (orbitAxis k v)) := by
    unfold profile
    exact continuous_id.prodMk continuous_const
  have hm : ∀ l ∈ Icc r t, profile ha.pos U V (orbitAxis k v) l ∈ domain s a :=
    fun l hl => profile_mem ha.pos U V (orbitAxis k v) (hc l hl)
  unfold action
  simpa only [intervalIntegral.integral_ofReal] using profile_phase b ρ ha hr hc (profile ha.pos U V (orbitAxis k v)) hm
    (weaken.continuous.comp hf).continuousOn w hw he (κ:=κ) («λ₀»:=z) hh

#print axioms action_cont
#print axioms action_constant

end ADM.Quantum.TorusAtlas.Clip.Boundary
