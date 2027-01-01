import GowdyVolumeAccelTravel
import GowdyVolumeAccelLayers
import Mathlib.Analysis.Convex.Deriv

/-! # Actual first moment of the log-volume distribution

The domain at one time propagates globally. Its velocity is at least
three quarters on unit vectors, yet its acceleration can have either sign.
-/
noncomputable section
namespace ADM.Gowdy.VolumeAccel
open History VolumeProp VolumeGraph VolumeRotor VolumeFlow Filter Real MeasureTheory
open scoped Topology InnerProductSpace
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3200
set_option maxRecDepth 3300

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open ArealFourier (fourier)
open VolumeTrace

variable {R : ℝ} {x z : Kin E} {A : Model E} {a : ℝ}

def clock (A : Model E) (a : ℝ) (x : Kin E) (b : ℝ) :=
  readout (fourier ((history A).U a b x))

theorem centered_eq (A : Model E) (a b : ℝ) (x : Kin E) :
    centered (fourier ((history A).U a b x)) =
      tails A a x a b + centered (fourier x) := by
  ext c
  simp only [centered,tails,Pi.add_apply,(history A).self,LinearIsometryEquiv.norm_map]
  ring

theorem first_preserved (S : Expansion A) (a b : ℝ) (hR : 0 ≤ R)
    (hz : TimesK z x) (hx : Band R x) (hb : Band R z) (hf : First (fourier x)) :
    First (fourier ((history A).U a b x)) := by
  rw [first_iff,centered_eq]
  exact (tails_integrable S a a b hR hz hx hb).add ((first_iff _).mp hf)

theorem clock_eq (S : Expansion A) (a : ℝ) (hR : 0 ≤ R)
    (hz : TimesK z x) (hx : Band R x) (hb : Band R z) (hf : First (fourier x)) :
    clock A a x = fun b => clockChange A a x b + readout (fourier x) := by
  funext b
  rw [clock,readout_eq (first_preserved S a b hR hz hx hb hf),centered_eq,
    integral_add' (tails_integrable S a a b hR hz hx hb) ((first_iff _).mp hf),← readout_eq hf]
  rfl

theorem clock_derivative (S : Expansion A) (a b : ℝ) (hR : 0 ≤ R)
    (hz : TimesK z x) (hx : Band R x) (hb : Band R z) (hf : First (fourier x)) :
    HasDerivAt (clock A a x) (packetVelocity A a x z b) b := by
  rw [clock_eq S a hR hz hx hb hf]
  exact (change_derivative S a b hR hz hx hb).add_const _

theorem clock_second (S : Expansion A) (a b : ℝ) (hR : 0 ≤ R)
    (hz : TimesK z x) (hx : Band R x) (hb : Band R z) (hf : First (fourier x)) :
    HasDerivAt (deriv (clock A a x)) (packetAcceleration A a z b) b := by
  have he : deriv (clock A a x) = packetVelocity A a x z :=
    funext fun t => (clock_derivative S a t hR hz hx hb hf).deriv
  rw [he]
  exact packet_derivative S a b x z

theorem clock_lower (S : Expansion A) (a b : ℝ) (hR : 0 ≤ R)
    (hz : TimesK z x) (hx : Band R x) (hb : Band R z) (hf : First (fourier x)) (hn : ‖x‖ = 1) :
    3/4 ≤ deriv (clock A a x) b := by
  rw [(clock_derivative S a b hR hz hx hb hf).deriv]
  simpa only [hn,one_pow,mul_one] using packet_lower A a b x z

theorem acceleration_continuous (S : Expansion A) (a : ℝ) (z : Kin E) :
    Continuous (packetAcceleration A a z) := by
  have hu : Continuous (fun t => (history A).U a t z) := by
    have h := (history A).joint.comp (show Continuous (fun t : ℝ => (a,t,z)) from
      continuous_const.prodMk (continuous_id.prodMk continuous_const))
    exact h
  have hn : Continuous (fun b => Lift (numerator A b) ((history A).U a b z)) := by
    simp_rw [S.numerator_eq,Lift,ContinuousLinearMap.add_compLpL,ContinuousLinearMap.smul_compLpL,
      ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,← Complex.coe_smul]
    have hs := Complex.continuous_ofReal.comp (Real.continuous_exp.pow 2)
    exact ((continuous_const.clm_apply hu).add (hs.smul
      (continuous_const.clm_apply hu)))
  have hk := Complex.continuous_re.comp (hu.inner hn)
  exact hk

theorem concave_near (S : Expansion A) (hR : 0 ≤ R)
    (hz : TimesK z x) (hx : Band R x) (hb : Band R z) (hf : First (fourier x))
    (h : packetAcceleration A a z a < 0) :
    ∃ d : ℝ, 0 < d ∧ StrictConcaveOn ℝ (Set.Ioo (a-d) (a+d)) (clock A a x) := by
  have hc : Continuous (clock A a x) := continuous_iff_continuousAt.mpr fun b =>
    (clock_derivative S a b hR hz hx hb hf).continuousAt
  obtain ⟨d,hd,hd'⟩ := Metric.eventually_nhds_iff.mp
    ((acceleration_continuous S a z).continuousAt.eventually (gt_mem_nhds h))
  refine ⟨d,hd,strictConcaveOn_of_deriv2_neg (convex_Ioo _ _) hc.continuousOn fun b h' => ?_⟩
  change deriv (deriv (clock A a x)) b < 0
  rw [(clock_second S a b hR hz hx hb hf).deriv]
  apply hd'
  rw [Real.dist_eq,abs_lt]
  have hh : b ∈ Set.Ioo (a-d) (a+d) := interior_subset h'
  constructor <;> linarith only [hh.1,hh.2]


#print axioms clock
#print axioms centered_eq
#print axioms first_preserved
#print axioms clock_eq
#print axioms clock_derivative
#print axioms clock_second
#print axioms clock_lower
#print axioms acceleration_continuous
#print axioms concave_near
end ADM.Gowdy.VolumeAccel
