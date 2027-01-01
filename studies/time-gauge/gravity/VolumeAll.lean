import VolumeExtension
import VolumeJointLaw
import ConeWKB

/-! # Agreement with unbounded-support histories at every positive volume -/
noncomputable section
namespace ADM.Cone.Volume
open KG KG.Observe KG.Observe.Measurement MeasureTheory Set Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 980000

variable {v κ q V : ℝ} {g : ℝ → ℂ} {Ψ : Field} {S : Set ℝ}

theorem slice_mem (hv : v ≠ 0) (hq : 0 ≤ q) (hg : ContDiff ℝ 2 g)
    (hm : MemLp g 2 (volume : Measure ℝ)) (hp : Physical v κ q Ψ)
    (hi : Starts κ g Ψ) (hV : 0 < V) : MemLp (slice Ψ V) 2 (volume : Measure ℝ) := by
  rw [slice_data hv hg hp hi hV]
  exact ((memLp_congr_ae (T_classical hv hq κ (Real.log V) hg hm)).mp
    (Lp.memLp _)).const_mul _

theorem observed_classical (hv : v ≠ 0) (hq : 0 ≤ q) (hg : ContDiff ℝ 2 g)
    (hm : MemLp g 2 (volume : Measure ℝ)) (hp : Physical v κ q Ψ)
    (hi : Starts κ g Ψ) (hV : 0 < V) (hS : MeasurableSet S) :
    (⟪hm.toLp g,effect (observe hv hq κ (Real.log V)) hS (hm.toLp g)⟫_ℂ).re =
      adjust κ (Real.log V)^2 * ∫ x in S, ‖slice Ψ V x‖^2 := by
  rw [born,Complex.ofReal_re,project_square,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (observe_classical hv hq hg hm hp hi hV)] with x hx
  rw [hx,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (adjust_pos _ _),mul_pow]

theorem classical_positive (hv : v ≠ 0) (hq : 0 ≤ q) (hk : κ ≠ 0) (hg : ContDiff ℝ 2 g)
    (hm : MemLp g 2 (volume : Measure ℝ)) (hn : 0 < mass g)
    (hp : Physical v κ q Ψ) (hi : Starts κ g Ψ) (hV : 0 < V) :
    0 < mass (slice Ψ V) := by
  have h0 : hm.toLp g ≠ 0 := by
    intro e
    rw [← WKB.trace_norm hm,e,norm_zero] at hn
    norm_num at hn
  have h := success_pos _ (observe_injective hv hq hk (Real.log V)) h0
  rw [observed_classical hv hq hg hm hp hi hV,setIntegral_univ] at h
  exact pos_of_mul_pos_right h (sq_nonneg _)

theorem born_classical (hv : v ≠ 0) (hq : 0 ≤ q) (hk : κ ≠ 0) (hg : ContDiff ℝ 2 g)
    (hm : MemLp g 2 (volume : Measure ℝ)) (hn : 0 < mass g)
    (hp : Physical v κ q Ψ) (hi : Starts κ g Ψ) (hV : 0 < V) (hS : MeasurableSet S) :
    conditional (observe hv hq κ (Real.log V)) (hm.toLp g) hS =
      (Read.position (slice Ψ V)).real S := by
  have h := classical_positive hv hq hk hg hm hn hp hi hV
  have hm' := slice_mem hv hq hg hm hp hi hV
  rw [conditional,observed_classical hv hq hg hm hp hi hV,
    observed_classical hv hq hg hm hp hi hV,setIntegral_univ,
    mul_div_mul_left _ _ (pow_ne_zero 2 (adjust_pos _ _).ne'),
    measureReal_def,WKB.position_apply hm' h hS,ENNReal.toReal_ofReal
      (div_nonneg (integral_nonneg fun _ => sq_nonneg _) h.le)]
  rfl

theorem joint_classical (ν : Measure ℝ) [IsProbabilityMeasure ν] (hv : v ≠ 0)
    (hq : 0 ≤ q) (hk : κ ≠ 0) (hg : ContDiff ℝ 2 g)
    (hm : MemLp g 2 (volume : Measure ℝ)) (hn : 0 < mass g) (hp : Physical v κ q Ψ)
    (hi : Starts κ g Ψ) {A : Set ℝ} (ha : MeasurableSet A) (hs : MeasurableSet S) :
    (⟪hm.toLp g,effect (joint ν hv hq κ) (ha.prod hs) (hm.toLp g)⟫_ℂ).re =
      ∫ s in A, (Read.position (slice Ψ (Real.exp s))).real S *
        ‖observe hv hq κ s (hm.toLp g)‖^2 ∂ν := by
  have h0 : hm.toLp g ≠ 0 := by
    intro e
    rw [← WKB.trace_norm hm,e,norm_zero] at hn
    norm_num at hn
  rw [joint_born ν hv hq hk h0 ha hs]
  apply integral_congr_ae
  refine ae_of_all _ (fun s => ?_)
  have h := born_classical hv hq hk hg hm hn hp hi (Real.exp_pos s) hs
  rw [Real.log_exp] at h
  dsimp only
  rw [h]

#print axioms slice_mem
#print axioms observed_classical
#print axioms classical_positive
#print axioms born_classical
#print axioms joint_classical
end ADM.Cone.Volume
