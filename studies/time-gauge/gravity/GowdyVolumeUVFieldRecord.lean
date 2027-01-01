import GowdyVolumeUVFieldLaw

/-! # The infinite sequence identifies area almost surely on every state -/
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

theorem law_compare (b : ℝ) (x y : State) (S : Set Stream) :
    (law b x).real S ≤ 2 * (law b y).real S + 2 * ‖x-y‖^2 :=
  Binary.record_compare (Binary.record_mass (commute b)) x y S

theorem null_of_dense (b : ℝ) (S : Set Stream)
    (h : ∀ y ∈ tailData, law b y S = 0) (x : State) : law b x S = 0 := by
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp (tail_dense x)
  have hv : Tendsto (fun i => 2 * ‖x-u i‖^2) atTop (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := x)).sub ht).norm.pow 2).const_mul (2:ℝ)
  refine (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    (le_antisymm (ge_of_tendsto hv (Eventually.of_forall fun i => ?_)) measureReal_nonneg)
  have hz := (measureReal_eq_zero_iff (measure_ne_top _ _)).mpr (h _ (hu i))
  simpa only [hz,mul_zero,zero_add] using law_compare b x (u i) S

theorem sample_limit (b : ℝ) (x : State) :
    ∀ᵐ ω ∂law b x, Tendsto (fun N => sample N ω) atTop (𝓝 (point b).re) := by
  apply ae_iff.mpr
  apply null_of_dense
  rintro y ⟨M,hy⟩
  exact ae_iff.mp (Tail.sample_limit (M := M) hy b)

theorem calibration {ω : Stream}
    (h : Tendsto (fun N => sample N ω) atTop (𝓝 (point b).re)) :
    (∀ᶠ N in atTop, sample N ω ∈ Ioo (0:ℝ) 1) ∧
    Tendsto (fun N => result N ω) atTop (𝓝 b) := by
  refine ⟨h.eventually (isOpen_Ioo.mem_nhds (response_range b)),?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp h _ (gap_pos b hε)] with N hn
  rw [Real.dist_eq] at hn ⊢
  exact (accuracy b ε (Bits.prefix N ω) hn).2

theorem result_limit (b : ℝ) (x : State) :
    ∀ᵐ ω ∂law b x, Tendsto (fun N => result N ω) atTop (𝓝 b) :=
  (sample_limit b x).mono fun _ h => (calibration h).2

theorem singular (hab : a ≠ b) (x y : State) : law a x ⟂ₘ law b y := by
  refine Measure.MutuallySingular.mk (ae_iff.mp (result_limit a x))
    (ae_iff.mp (result_limit b y)) ?_
  intro ω _
  exact or_iff_not_imp_left.mpr fun ha hb => hab (tendsto_nhds_unique (not_not.mp ha) hb)

#print axioms law_compare
#print axioms null_of_dense
#print axioms sample_limit
#print axioms calibration
#print axioms result_limit
#print axioms singular

end ADM.Gowdy.VolumeUV.Field
