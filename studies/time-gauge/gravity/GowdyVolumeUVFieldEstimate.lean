import GowdyVolumeUVFieldError

/-! # A calibration in closed form independent of the input and target area -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Field
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Product (Op Vacuum Space cutoff)
open VolumeUVProduct (Admissible implement implement_tendsto)
open Weyl (phase phase_add phase_norm phase_zero phase_cont)
open scoped InnerProductSpace ComplexConjugate
open History (Kin Dynamics)
open MeasureTheory VolumeUVDirect
open VolumeUVCdf (cdf)
open ArealFourier (fourier tensor tensor_norm tensor_ae)

open Set
variable {k a A s : ℝ} {r : ℝ → ℝ}
variable {b L U : ℝ}


open VolumeUVDirect (constLift constLift_ae constLift_mean)
variable {x y : State} {N n : ℕ}

/-- Values outside (0,1) are recorded as a failed trial by the error event below. -/
def estimate {N : ℕ} (e : Fin N → Bool) : ℝ :=
  Real.log (Binary.read e / (1 - Binary.read e)) / 2

def gap (b ε : ℝ) := min ((point b).re - (point (b-ε)).re)
  ((point (b+ε)).re - (point b).re)

theorem response_range (b : ℝ) : (point b).re ∈ Ioo (0:ℝ) 1 := by
  rw [response]
  exact ⟨by positivity,(div_lt_iff₀ (by positivity)).mpr
    (by rw [one_mul]; linarith [show 0 < Real.exp (-b)^2 by positivity])⟩

theorem response_cont : Continuous (fun b => (point b).re) := by
  simp_rw [response]
  exact continuous_const.div (by fun_prop) (fun _ => by positivity)

theorem estimate_inverse (e : Fin N → Bool) (he : Binary.read e ∈ Ioo (0:ℝ) 1) :
    (point (estimate e)).re = Binary.read e := by
  have hp := he.1
  have hn := sub_pos.mpr he.2
  rw [response,← Real.exp_nat_mul]
  have h : (↑(2:ℕ):ℝ)* -estimate e = -Real.log (Binary.read e / (1-Binary.read e)) := by
    unfold estimate
    push_cast
    ring
  rw [h,Real.exp_neg,Real.exp_log (div_pos hp hn),inv_div]
  field_simp
  ring

theorem gap_pos (b : ℝ) {ε : ℝ} (he : 0 < ε) : 0 < gap b ε :=
  lt_min (sub_pos.mpr (response_strict (by linarith : b-ε < b)))
    (sub_pos.mpr (response_strict (by linarith : b < b+ε)))

theorem gap_cont (ε : ℝ) : Continuous (fun b => gap b ε) :=
  (response_cont.sub (response_cont.comp (continuous_id.sub continuous_const))).min
    ((response_cont.comp (continuous_id.add continuous_const)).sub response_cont)

theorem accuracy (b ε : ℝ) (e : Fin N → Bool)
    (h : |Binary.read e - (point b).re| < gap b ε) :
    Binary.read e ∈ Ioo (0:ℝ) 1 ∧ |estimate e - b| < ε := by
  obtain ⟨hl,hu⟩ := lt_min_iff.mp h
  have h₁ : (point (b-ε)).re < Binary.read e := by linarith [(abs_lt.mp hl).1]
  have h₂ : Binary.read e < (point (b+ε)).re := by linarith [(abs_lt.mp hu).2]
  have he : Binary.read e ∈ Ioo (0:ℝ) 1 :=
    ⟨(response_range _).1.trans h₁,h₂.trans (response_range _).2⟩
  rw [← estimate_inverse e he] at h₁ h₂
  have ht : b-ε < estimate e := response_strict.lt_iff_lt.mp h₁
  have ht' : estimate e < b+ε := response_strict.lt_iff_lt.mp h₂
  exact ⟨he,abs_lt.mpr ⟨by linarith,by linarith⟩⟩

#print axioms response_range
#print axioms response_cont
#print axioms estimate_inverse
#print axioms gap_pos
#print axioms gap_cont
#print axioms accuracy

end ADM.Gowdy.VolumeUV.Field
