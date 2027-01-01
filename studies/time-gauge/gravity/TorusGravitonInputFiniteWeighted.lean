import TorusGravitonInputFiniteSecond

/-! # Weighted summability of the full mass and stiffness series -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site idx)
open AntiWick.Infinite (AllMode AllOcc Space neutral analyze law)
open AntiWick.Infinite.Occupation (TotalBound ModeBound)
open AntiWick.Infinite.Packet (Labels)
open TorusAtlas (Atlas weaken weakCoord)
open TorusAtlas.Clip (Window Slots data)
open TorusAtlas.Clip.Boundary (particles)
open TensorForm (Index K K_pos K_ge_one)
open LatticeAtlas (coefficient envelope envelope_pos site)
open Noise
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 900000
variable {s c a d m B : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {x : ↥neutral} {F : Labels → Slots}

variable {v : Space}
open TorusAtlas.Clip (single_cont single_le bound_wave)

theorem InputMoments.weighted (h : InputMoments v B) (hf : InputBound F d m)
    (ha : 0 < a) (hm : 0 < m) (W : Index → ℝ)
    (hW : ∀ i, 0 ≤ W i) (hK : ∀ i, W i ≤ K i ^ 2) :
    Integrable (fun z => (∑' i, W i * modeValue ha F i z ^ 2) * inputMass v z) (law AllMode) ∧
      (∫ z, (∑' i, W i * modeValue ha F i z ^ 2) * inputMass v z ∂law AllMode) ≤
        waveConstant a * m ^ ((9:ℝ)/5) * B := by
  let f (i : Index) (z : Labels) := W i * modeValue ha F i z ^ 2
  have hc (i) : Continuous (f i) := continuous_const.mul ((hf.mode_cont ha i).pow 2)
  have hb (i z) : ‖f i z‖ ≤ waveWeight i * a ^ 2 := by
    have he := envelope_pos i
    have hr : envelope i ^ 2 ≤ envelope i ^ ((1:ℝ)/5) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge he (envelope_small i) (by norm_num)
    have hs := pow_le_pow_left₀ (abs_nonneg _) (mode_cap ha F i z) 2
    rw [sq_abs,mul_pow] at hs
    dsimp only [f]
    rw [Real.norm_of_nonneg (mul_nonneg (hW i) (sq_nonneg _)),waveWeight,mul_assoc]
    exact mul_le_mul ((hK i).trans (pow_le_pow_right₀ (K_ge_one i) (by norm_num : 2 ≤ 4)))
      (hs.trans (mul_le_mul_of_nonneg_right hr (sq_nonneg _))) (sq_nonneg _) (pow_nonneg (K_pos i).le _)
  have hs := waveWeight_sum.mul_right (a ^ 2)
  letI := AntiWick.Infinite.allMode_countable
  have hi := AntiWick.Infinite.diagonal_integrable (fun z => ∑' i, f i z)
    (continuous_tsum hc hs hb).measurable (C:=∑' i, waveWeight i * a^2)
    (fun z => by rw [← Real.norm_eq_abs]; exact tsum_of_norm_bounded hs.hasSum (fun i => hb i z)) v
  have ht := hasSum_integral_of_dominated_convergence (μ:=law AllMode)
    (F:=fun i z => f i z * inputMass v z)
    (f:=fun z => (∑' i, f i z) * inputMass v z) (fun i z => waveWeight i * a^2 * inputMass v z)
    (fun i => (hc i).aestronglyMeasurable.mul (inputMass_integrable v).aestronglyMeasurable)
    (fun i => ae_of_all _ fun z => by
      rw [norm_mul,Real.norm_of_nonneg (inputMass_nonneg v z)]
      exact mul_le_mul_of_nonneg_right (hb i z) (inputMass_nonneg v z))
    (ae_of_all _ fun z => hs.mul_right (inputMass v z))
    (by simp only [tsum_mul_right]; exact (inputMass_integrable v).const_mul _)
    (ae_of_all _ fun z => (hs.of_norm_bounded (f:=fun i => f i z)
      (fun i => hb i z)).hasSum.mul_right _)
  refine ⟨hi,hasSum_le (fun i => ?_) ht
    (((waveWeight_sum.hasSum.mul_right (clipScale a)).mul_right (m ^ ((9:ℝ)/5))).mul_right B)⟩
  dsimp only [f]
  simp only [mul_assoc (W i),integral_const_mul]
  refine le_trans (mul_le_mul (hK i) (h.wave hf ha hm i)
    (integral_nonneg fun z => mul_nonneg (sq_nonneg _) (inputMass_nonneg v z)) (sq_nonneg _)) ?_
  rw [waveWeight]
  exact le_of_eq (by ring)

#print axioms InputMoments.weighted

end ADM.Quantum.Osgood.Pair
