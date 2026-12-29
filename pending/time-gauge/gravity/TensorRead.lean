import TensorSample

/-! # Reading the exact tensor history from a bit per copy

The table is calibrated against the limiting Gaussian. The same table
works before taking the limit, simultaneously for all sufficiently
large action multipliers M and all volumes V in the chosen slab. -/
noncomputable section
namespace ADM.Cone.Volume.WKB
open Quantum.HJ Quantum.HJ.Flow Read Set MeasureTheory
set_option maxHeartbeats 1180000

def reliable {e : ℚ} (he : 0 < e) {N : ℕ} (D : (single he).Counts N → ℚ)
    (δ ρ V : ℝ) (Ψ : Field) : Prop :=
  IsProbabilityMeasure (repetitions (slice Ψ V) N) ∧
    MeasurableSet (success (single he) D δ V) ∧
    1 - ρ ≤ (repetitions (slice Ψ V) N).real (success (single he) D δ V)

theorem one_bit {c k T : ℝ} (hc : c ≠ 0) (hk : 0 < k) (ht : 1 ≤ T) :
    ∃ L C : ℝ, Calibrated c k T L ∧ 0 ≤ C ∧
      ∀ δ : ℝ, 0 < δ → ∃ e : ℚ, ∃ he : 0 < e, L*δ/16 < (e:ℝ) ∧ (e:ℝ) < L*δ/8 ∧
      ∀ N : ℕ, 0 < N → ∃ D : (single he).Counts N → ℚ,
        Test.Accurate (T := doubled he) (tensor c k (datum c)) (Icc 1 T) δ D ∧
        ∀ M : ℝ, C < M → 64*C/(L*δ) ≤ M →
          ∀ ρ : ℝ, 0 < ρ → 64 / ((L*δ)^2 * ρ) ≤ (N:ℝ) →
          ∀ V ∈ Icc 1 T, reliable he D δ ρ V (exactWave M c k (tensor c k (datum c))) := by
  obtain ⟨L,hL⟩ := calibration hk ht c
  obtain ⟨J,K,b⟩ := tensor_bounds hc hk (damped hc) ht
  let C := constant c T J K
  have hC : 0 ≤ C := div_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
  refine ⟨L,C,hL,hC,fun δ hd => ?_⟩
  have hp := mul_pos hL.1 hd
  obtain ⟨e,hl,hu⟩ := exists_rat_btwn (show L*δ/16 < L*δ/8 by linarith)
  have he : 0 < e := by exact_mod_cast (show 0 < (e:ℝ) by linarith)
  refine ⟨e,he,hl,hu,fun N hn => ?_⟩
  obtain ⟨D,ha⟩ := (resolves hc hk hL he hu).table hd N
  refine ⟨D,ha,fun M hm hM ρ hr hN V hV => ?_⟩
  have hm' := hC.trans_lt hm
  have hx := (div_lt_one hm').mpr hm
  have hmax : 4 * (C/M) ≤ (e:ℝ) := by
    rw [← mul_div_assoc,div_le_iff₀ hm']
    nlinarith [(div_le_iff₀ hp).mp hM,mul_lt_mul_of_pos_right hl hm']
  have hf := tensor_envelope hc hk (damped hc) T
  have hi := tensor_mem hc hk (damped hc) 1
  have hu := hf.exact_mem b hi hm' hc hV
  have hz := (hf.event_bound b hm' hc hV (tensor_normalized hc hk (damped hc) V) hx).1
  have hA : Test.Accurate (T := single he) (exactWave M c k (tensor c k (datum c)))
      (Icc 1 T) δ D :=
    accurate_transfer ha fun W hW =>
      (hf.tail_bound b hi hm' hc hW (tensor_normalized hc hk (damped hc) W) hx 1).trans hmax
  obtain ⟨hP,hS⟩ := l2_sampling (Ψ := exactWave M c k (tensor c k (datum c))) (V := V)
    (single he) N hu hz
  letI := hP
  obtain ⟨hmz,hrisk⟩ := hA.reliable hV hS hn
  exact ⟨hP,hmz,(sub_le_sub_left (sample_cost he hL.1 hd hr hl hn hN) 1).trans hrisk⟩

#print axioms one_bit
end ADM.Cone.Volume.WKB
