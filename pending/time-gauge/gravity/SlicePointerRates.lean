import SlicePointerAmplify

/-! # Uniform calibration and pulse cost, without optimizing the input state -/
noncomputable section
namespace ADM.Slice.Pointer
open Pair ContinuousLinearMap
open scoped Topology InnerProductSpace ComplexConjugate InnerProduct Real
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1400000


open Quantum Filter Set
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open Motion (Launch WaveBounds)
open Motion.Readout (meter speed speed_pos)
open AntiWick.Infinite (neutral vacuum vacuum_unit)
open Sharp.Free (path)
open TorusUnitary (Path)
open NeutralPoint (gain gain_pos)
open LocalForm (metric metric_self)
open Restart (atSlice Near)
variable {s c a p ε T h r t : ℝ} {u : Atlas s c} {γ : ℝ → TorusAtlas.State}
attribute [local instance] Quantum.TorusUnitary.Path.realE

open Kick (pulse)

theorem pulse_budget (ha : 0 < a) (ρ : TorusQuantum.Width) (hh : 0 < h) (p : ℝ) :
    ∃ V : Gate ↥neutral, (∀ x, V x = pulse a ρ 2 h p x) ∧
      ‖(Complex.I * ((a*p/h:ℝ):ℂ)) • meter a ρ 2 h‖ ≤ a*|p|/h := by
  refine ⟨(Kick.pulsePath a ρ 2 h).evolve (-(a/h)) 0 p,fun _ => rfl,?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [smul_apply,norm_smul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_div,abs_mul,abs_of_pos hh,abs_of_pos ha]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact ((meter a ρ 2 h).le_of_opNorm_le (Motion.Readout.contraction _ _ _ _) x).trans_eq
    (one_mul _)

variable (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)

/-- A null prediction for both frequency tests under exact reduced commutation. -/
theorem null (p h r t : ℝ)
    (hc : Commute (LocalForm.metric β ρ w h r) (LocalForm.metric β ρ w h t)) :
    direct β ρ w h r t p = 1/2 ∧ boosted β ρ w h r t p = 1/2 := by
  have he : direct β ρ w h r t p = 1/2 := by
    unfold direct
    simp_rw [show ∀ q : ℝ, port β ρ w h r t (input a ρ p h q) = 1/2 from
      fun q => fair β ρ w h r t hc (unit_input a ρ p h q)]
    simp
  refine ⟨he,?_⟩
  have hh := amplification β ρ w h r t p
  rw [he] at hh
  linarith only [hh]

theorem frequency_scale (p r t : ℝ) (hh : 0 < h) :
    h * (boosted β ρ w h r t p - 1/2) = a*p * (direct β ρ w h r t p - 1/2) := by
  have hi := amplification β ρ w h r t p
  rw [div_mul_eq_mul_div,eq_div_iff hh.ne'] at hi
  linarith only [hi]

/-- The frequency of the pulse/no-pulse bit has a signed slope. The estimate
does not deteriorate as the two query times approach each other. -/
theorem calibration (q : Launch u a 2 p T ε γ) (hb : WaveBounds u a)
    {η : ℝ} (hη : 0 < η) :
    Near (fun h r t => |boosted β ρ w h r t p - 1/2 - (Motion.Readout.speed u a 2 p/2)*(t-r)|
      ≤ η * |t-r|) := by
  refine (Restart.secant q w hb β ρ (show 0 < 4*η by positivity)).mono fun h r t hq => ?_
  rw [← (boosted_law β ρ w h r t p).2] at hq
  rw [abs_le] at hq ⊢
  constructor <;> linarith only [hq.1,hq.2]

/-- Given any L below the limiting frequency slope, the boosted bit departs
from fair by at least L times the elapsed time. Its sign recovers the ordering.
The direct commutator bit has a known sign and pays the Planck scale. -/
theorem gaps (q : Launch u a 2 p T ε γ) (hb : WaveBounds u a)
    {L : ℝ} (hL : L < Motion.Readout.speed u a 2 p/2) :
    Near (fun h r t =>
      (r ≤ t → 1/2 + L*(t-r) ≤ boosted β ρ w h r t p) ∧
      (t ≤ r → boosted β ρ w h r t p ≤ 1/2 - L*(r-t)) ∧
      L*|t-r| ≤ |boosted β ρ w h r t p - 1/2| ∧
      (L/(a*|p|))*h*|t-r| ≤ |direct β ρ w h r t p - 1/2|) := by
  refine ((calibration β ρ w q hb (sub_pos.mpr hL)).and
    (Near.planck (q:=fun h => 0 < h) self_mem_nhdsWithin)).mono ?_
  rintro h r t ⟨he,hh⟩
  have hf : r ≤ t → 1/2 + L*(t-r) ≤ boosted β ρ w h r t p := by
    intro hr
    rw [abs_of_nonneg (sub_nonneg.mpr hr)] at he
    linarith only [(abs_le.mp he).1]
  have hg : t ≤ r → boosted β ρ w h r t p ≤ 1/2 - L*(r-t) := by
    intro hr
    rw [abs_of_nonpos (sub_nonpos.mpr hr)] at he
    linarith only [(abs_le.mp he).2]
  have ht : L * |t-r| ≤ |boosted β ρ w h r t p - 1/2| := by
    rcases le_total r t with hrt|hrt
    · rw [abs_of_nonneg (sub_nonneg.mpr hrt)]
      exact (by linarith only [hf hrt] : L*(t-r) ≤ boosted β ρ w h r t p - 1/2).trans (le_abs_self _)
    · rw [abs_of_nonpos (sub_nonpos.mpr hrt)]
      exact (by linarith only [hg hrt] : L* -(t-r) ≤ -(boosted β ρ w h r t p - 1/2)).trans (neg_le_abs _)
  refine ⟨hf,hg,ht,?_⟩
  have hs := congrArg abs (frequency_scale β ρ w p r t hh)
  rw [abs_mul,abs_of_pos hh,abs_mul,abs_mul,abs_of_pos w.pos] at hs
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀' (mul_pos w.pos (abs_pos.mpr q.nonzero)),
    ← hs]
  linarith only [mul_le_mul_of_nonneg_left ht hh.le]

/-- A *fixed* nonzero launch parameter, and common constants and time interval
for every small h. The input used at r is independent of both times. -/
theorem fixed (hb : WaveBounds u a) :
    ∃ p L : ℝ, 0 < |p| ∧ |p| < 1 ∧ 0 < L ∧ Near (fun h r t =>
      L * |t-r| ≤ |boosted β ρ w h r t p - 1/2| ∧
      (L/(a*|p|))*h*|t-r| ≤ |direct β ρ w h r t p - 1/2|) := by
  obtain ⟨p,T,ε,γ,hp,q⟩ := Motion.launch w 2 zero_lt_one
  have hs := half_pos (speed_pos w.pos q.clock)
  exact ⟨p,_,abs_pos.mpr q.nonzero,hp,half_pos hs,
    (gaps β ρ w q hb (half_lt_self hs)).mono fun _ _ _ hg => hg.2.2⟩

#print axioms pulse_budget
#print axioms null
#print axioms calibration
#print axioms gaps
#print axioms fixed
end ADM.Slice.Pointer
