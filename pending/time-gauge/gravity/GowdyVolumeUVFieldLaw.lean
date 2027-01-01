import GowdyVolumeUVFieldDense
import GowdyVolumeUVFieldEstimate
import GowdyBinaryLaw
import GowdyBitsLimit
import GowdyBinaryExt

/-! # One infinite record and its strong law for a dense class of states -/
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

abbrev Stream : Type := ℕ → Bool
def law (b : ℝ) (x : State) := Binary.recordLaw (observable b) x
def sample (N : ℕ) (ω : Stream) := Binary.read (Bits.prefix N ω)
def result (N : ℕ) (ω : Stream) := estimate (Bits.prefix N ω)

instance finite_law (b : ℝ) (x : State) : IsFiniteMeasure (law b x) :=
  Binary.record_finite _ _

theorem law_prob (b : ℝ) (hx : ‖x‖ = 1) : IsProbabilityMeasure (law b x) :=
  Binary.record_prob (commute b) hx

theorem law_finite (b : ℝ) (x : State) (N : ℕ) (S : Finset (Fin N → Bool)) :
    (law b x).real {ω | Bits.prefix N ω ∈ S} = (instrument b N).mass x S :=
  Binary.record_mass (commute b) x N S

theorem sample_measurable (N : ℕ) : Measurable (sample N) :=
  (measurable_of_finite Binary.read).comp (Bits.prefix_measurable N)

theorem result_measurable (N : ℕ) : Measurable (result N) :=
  (measurable_of_finite estimate).comp (Bits.prefix_measurable N)

theorem sample_error (b : ℝ) (x : State) (hN : 0 < N) :
    Integrable (fun ω => (sample N ω - (point b).re)^2) (law b x) ∧
      (∫ ω, (sample N ω - (point b).re)^2 ∂law b x) ≤ budget b N x := by
  have ht := Binary.record_moment (commute b) x N (fun e => (Binary.read e - (point b).re)^2)
  exact ⟨ht.1,ht.2.le.trans (variance b hN x)⟩

theorem Tail.sample_limit {M : ℕ} (h : Tail M x) (b : ℝ) :
    ∀ᵐ ω ∂law b x, Tendsto (fun N => sample N ω) atTop (𝓝 (point b).re) := by
  have hsq : ∀ᵐ ω ∂law b x, Tendsto (fun m : ℕ => sample (m^2) ω) atTop
      (𝓝 (point b).re) := by
    apply Binary.ae_of_sq_moment (C := 6*‖x‖^2) sample_measurable
    filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop M] with m hm hM
    have hp : 0 < m^2 := pow_pos hm _
    obtain ⟨hi,he⟩ := sample_error b x hp
    refine ⟨hi,he.trans ((h.budget_bound b (by nlinarith : M ≤ m^2) hp).trans ?_)⟩
    rw [Nat.cast_pow]
    have hm' : (0:ℝ) < m := by exact_mod_cast hm
    have hM' : (M:ℝ) ≤ m := by exact_mod_cast hM
    have hh := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ M) hM' 2
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hh (sq_nonneg ‖x‖)]
  exact hsq.mono fun ω hω => Binary.read_limit_of_sq (f := ω) hω

#print axioms law_prob
#print axioms law_finite
#print axioms sample_measurable
#print axioms result_measurable
#print axioms sample_error
#print axioms Tail.sample_limit

end ADM.Gowdy.VolumeUV.Field
