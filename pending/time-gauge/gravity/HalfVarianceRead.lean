import HalfVarianceEvents
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Explicit preparations and distinct Born probabilities
Repeated application of the polynomial representative to the constant
test gives a family of states with exactly computable cumulative laws.
-/
noncomputable section
namespace ADM.Quantum.HalfFock.Variance
open MeasureTheory Set Filter
open scoped InnerProductSpace ComplexConjugate Polynomial
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 245000

def level : ℕ → P
  | 0 => 1
  | n+1 => liftVar (level n)

theorem poly_level (n : ℕ) : poly (level n) = Polynomial.X ^ n := by
  induction n with
  | zero => rw [level,poly_one,pow_zero]
  | succ n ih => rw [level,poly_liftVar,ih,pow_succ']

theorem level_ae (n : ℕ) : ⇑(rig (level n)) =ᵐ[μ] fun t => ((t.val^n:ℝ):ℂ) := by
  filter_upwards [rig_ae (level n)] with t ht
  rw [ht,← poly_sqrt _ t.property.1,poly_level,Polynomial.eval_pow,Polynomial.eval_X,
    Complex.ofReal_pow]

private theorem integral_below (n : ℕ) {b : ℝ} (hb : b ∈ Band) :
    (∫ t in below b, t.val^n ∂μ) = b^(n+1) / (n+1:ℝ) := by
  rw [← integral_indicator (below_measurable b)]
  change (∫ t : Band, (Iic b).indicator (fun x : ℝ => x^n) t.val ∂μ) = _
  have he : Iic b ∩ Band = Icc 0 b := by
    ext x
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans hb.2⟩⟩
  rw [μ,Chern.Hilbert.interval,integral_subtype_comap measurableSet_Icc,
    integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,he,
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hb.1,
    integral_pow,zero_pow (Nat.succ_ne_zero n),sub_zero]

theorem level_probability (n : ℕ) {b : ℝ} (hb : b ∈ Band) :
    ‖event (below_measurable b) (rig (level n))‖^2 =
      b^(2*n+1) / ((2*n:ℕ)+1:ℝ) := by
  let x := rig (level n)
  let hs := below_measurable b
  have hm : ⟪event hs x,event hs x⟫_ℂ = ⟪x,event hs (event hs x)⟫_ℂ :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (event_selfAdjoint hs)) _ _
  apply Complex.ofReal_injective
  have hnorm : ((‖event hs x‖^2:ℝ):ℂ) = ⟪event hs x,event hs x⟫_ℂ := by
    rw [Complex.ofReal_pow]
    exact (inner_self_eq_norm_sq_to_K (𝕜:=ℂ) (event hs x)).symm
  change ((‖event hs x‖^2:ℝ):ℂ) = _
  rw [hnorm,hm,event_idem,event_inner,
    ← integral_below _ hb,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (level_ae n)] with t ht
  change ⟪rig (level n) t,rig (level n) t⟫_ℂ = _
  rw [ht,RCLike.inner_apply,Complex.conj_ofReal,← Complex.ofReal_mul,← pow_add,← two_mul]

def packet (n : ℕ) : P := (Real.sqrt ((2*n:ℕ)+1:ℝ) : ℂ) • level n

theorem packet_probability (n : ℕ) {b : ℝ} (hb : b ∈ Band) :
    ‖event (below_measurable b) (rig (packet n))‖^2 = b^(2*n+1) := by
  rw [packet,map_smul,map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt (by positivity),
    level_probability n hb,mul_div_cancel₀ _ (by positivity)]

theorem packet_norm (n : ℕ) : ‖rig (packet n)‖ = 1 := by
  have hu (x : Physical) : event (below_measurable 1) x = x := by
    apply Lp.ext
    filter_upwards [event_ae (below_measurable 1) x] with t ht
    exact ht.trans (indicator_of_mem (show t ∈ below 1 from t.property.2) _)
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  simpa only [hu,one_pow] using packet_probability n (b:=1) ⟨zero_le_one,le_rfl⟩

theorem packet_distinct {n m : ℕ} (h : n < m) {b : ℝ} (hb : b ∈ Ioo (0:ℝ) 1) :
    ‖event (below_measurable b) (rig (packet m))‖^2 <
      ‖event (below_measurable b) (rig (packet n))‖^2 := by
  have hb' : b ∈ Band := ⟨hb.1.le,hb.2.le⟩
  rw [packet_probability _ hb',packet_probability _ hb']
  exact pow_lt_pow_right_of_lt_one₀ hb.1 hb.2 (by omega)

#print axioms poly_level
#print axioms level_probability
#print axioms packet_probability
#print axioms packet_norm
#print axioms packet_distinct
end ADM.Quantum.HalfFock.Variance
