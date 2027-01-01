import TorusFluctVacModes

/-! # Summing the clipped coefficient bounds over all physical modes -/
noncomputable section
namespace ADM.Quantum.Osgood.Noise
open MeasureTheory
open AntiWick.Infinite
open AntiWick.Infinite.Packet (Labels)
open LatticeCharge (Site idx)
open TensorForm (Index K K_pos K_ge_one)
open LatticeAtlas (coefficient envelope envelope_pos site)
open TorusAtlas (Atlas weaken weakCoord)
open TorusAtlas.Clip (Window Slots rawQ rawP data)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000

variable {m a d : ℝ} {F : Labels → Slots}

def waveConstant (a : ℝ) := (∑' i, waveWeight i) * clipScale a

theorem waveConstant_nonneg (ha : 0 < a) : 0 ≤ waveConstant a :=
  mul_nonneg (tsum_nonneg waveWeight_nonneg) (clipScale_nonneg ha)

/-- The same estimate works with mass weights or with stiffness weights.
Use the deterministic cap for uniform convergence and the sharper bound on
each mean for the rate. -/
theorem InputBound.weighted (h : InputBound F d m) (ha : 0 < a) (hm : 0 < m)
    (W : Index → ℝ) (hW : ∀ i, 0 ≤ W i) (hK : ∀ i, W i ≤ K i ^ 2) :
    Integrable (fun z => ∑' i, W i * modeValue ha F i z ^ 2) (law AllMode) ∧
      (∫ z, ∑' i, W i * modeValue ha F i z ^ 2 ∂law AllMode) ≤
        waveConstant a * m ^ ((9:ℝ)/5) := by
  let f (i : Index) (z : Labels) := W i * modeValue ha F i z ^ 2
  have hc (i) : Continuous (f i) := continuous_const.mul ((h.mode_cont ha i).pow 2)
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
  refine ⟨(integrable_const _).mono' (continuous_tsum hc hs hb).aestronglyMeasurable
    (ae_of_all _ fun z => tsum_of_norm_bounded hs.hasSum (fun i => hb i z)),?_⟩
  have ht := hasSum_integral_of_dominated_convergence (μ:=law AllMode) (F:=f)
    (f:=fun z => ∑' i, f i z) (fun i _ => waveWeight i * a ^ 2)
    (fun i => (hc i).aestronglyMeasurable) (fun i => ae_of_all _ (hb i))
    (ae_of_all _ fun _ => hs) (integrable_const _)
    (ae_of_all _ fun z => (hs.of_norm_bounded (f:=fun i => f i z) (fun i => hb i z)).hasSum)
  refine hasSum_le (fun i => ?_) ht
    ((waveWeight_sum.hasSum.mul_right (clipScale a)).mul_right (m ^ ((9:ℝ)/5)))
  dsimp only [f]
  rw [integral_const_mul,waveWeight]
  refine le_trans ?_ (le_of_eq (show K i ^ 2 * (K i ^ 2 * (envelope i ^ ((1:ℝ)/5) *
    clipScale a * m ^ ((9:ℝ)/5))) = _ from by ring))
  exact mul_le_mul (hK i) (h.mode_second ha hm i)
    (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)

theorem InputBound.mass (h : InputBound F d m) (ha : 0 < a) (hm : 0 < m) (hm' : m ≤ 1) :
    Integrable (fun z => physicalMass (weakCoord (TorusAtlas.Clip.bound ha (F z))))
        (law AllMode) ∧
      (∫ z, physicalMass (weakCoord (TorusAtlas.Clip.bound ha (F z))) ∂law AllMode) ≤
        (5 * d ^ 2 + waveConstant a) * m ^ ((9:ℝ)/5) := by
  obtain ⟨hi,hb⟩ := h.weighted ha hm (fun _ => 1) (fun _ => zero_le_one)
    (fun i => one_le_pow₀ (K_ge_one i))
  simp only [one_mul,modeValue] at hi hb
  have ht := fun g (_ : g ∈ (Finset.univ : Finset (Fin 5))) => (h.shear_second ha g).1
  have hfin := integrable_finset_sum Finset.univ ht
  simp only [physicalMass_apply]
  refine ⟨hfin.add hi,?_⟩
  rw [integral_add hfin hi,integral_finset_sum _ ht,add_mul]
  refine add_le_add ((Finset.sum_le_sum (fun g _ => (h.shear_second ha g).2)).trans ?_) hb
  have hm2 : m ^ 2 ≤ m ^ ((9:ℝ)/5) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hm hm' (by norm_num)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_pow]
  rw [← mul_assoc]
  norm_num
  exact mul_le_mul_of_nonneg_left hm2 (by positivity)

theorem InputBound.stiff (h : InputBound F d m) (ha : 0 < a) (hm : 0 < m) :
    Integrable (fun z => stiffness (weakCoord (TorusAtlas.Clip.bound ha (F z))))
        (law AllMode) ∧
      (∫ z, stiffness (weakCoord (TorusAtlas.Clip.bound ha (F z))) ∂law AllMode) ≤
        waveConstant a * m ^ ((9:ℝ)/5) := by
  simpa only [stiffness_value,mul_pow,modeValue] using
    h.weighted ha hm (fun i => K i ^ 2) (fun _ => sq_nonneg _) (fun _ => le_rfl)

#print axioms InputBound.weighted
#print axioms InputBound.mass
#print axioms InputBound.stiff
end ADM.Quantum.Osgood.Noise
