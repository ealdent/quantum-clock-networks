import TorusOrbitEnergyStaticLogResidual

/-! # Cancellation of the anisotropic Hessian under the actual clipped bracket -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology Uniformity ContDiff
open Real (exp log)
open LatticeCharge (Site idx)
open TensorForm (Index K K_pos K_ge_one)
open LatticeAtlas (envelope envelope_pos site budget coefficient loss loss_pos)
open TorusAtlas (Atlas Ball Coord wave shearUnit weaken weakCoord frame frame_pair)
open TorusAtlas.Clip (Slots slots Window domain domain_iff compact compactSet mem_compactSet)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
open TorusModuli (Hom)
variable {T D C B J a s c r t : ℝ} {u : Atlas s c} {w : Window u a} {e : Hom}
  {d y z : ChartState} {x p : Coord} {i : Site} {b : Band}
open TorusAtlas (weaken_apply weakCoord_apply)
open LatticeAtlas (lighter lighter_apply)
variable {L : ℝ}
variable {E W : ℝ}

theorem static_split (u : Atlas s c) (e : Hom) (d : ChartState) (a : ℝ)
    (x p : Slots) (b : Band) :
    bandDar a x p (staticJet u e d) (clockJet u d) b =
      bandDar a x p (penaltyJet u e d) ((-4/c) • staticA u e d) b +
        bandDar a x p (staticJet u e d) (staticError u e d) b := by
  simp only [bandDar,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [dar,penaltyJet,staticError,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

theorem penalty_product (M : Margin u a e) (h : StaticBounds u a e L)
    (hd : d ∈ domain s a) (hu : Estatic u e d ≤ D / exp 1) (b : Band) :
    magBand (penaltyJet u e d) b * magBand ((-4/c) • staticA u e d) b ≤
      (64 * L * |-4/c| * phi D (Estatic u e d)) / bandFreq b^4 := by
  have hk := bandFreq_pos b
  have he := E_pos M h hd
  have hl := h.pos
  rw [mag_smul]
  refine (mul_le_mul (penalty_mag M h hd b)
    (mul_le_mul_of_nonneg_left (static_mag M h hd b) (abs_nonneg (-4/c)))
    (mul_nonneg (abs_nonneg _) (magBand_nonneg _ _)) (by positivity)).trans ?_
  calc
    _ = 64 * L * |-4/c| * (Real.sqrt (Estatic u e d))^2 / bandFreq b^6 := by
      field_simp
      ring
    _ ≤ _ := by
      rw [Real.sq_sqrt he]
      have hy : 0 ≤ 64 * L * |-4/c| := mul_nonneg (mul_nonneg (by norm_num) hl.le) (abs_nonneg _)
      exact div_le_div₀ (mul_nonneg hy (he.trans (cost_phi he hu)))
        (mul_le_mul_of_nonneg_left (cost_phi he hu) hy) (by positivity)
        (pow_le_pow_right₀ (bandFreq_one b) (by norm_num))

theorem error_product (M : Margin u a e) (h : StaticBounds u a e L)
    (hd : d ∈ domain s a) (hu : Estatic u e d ≤ D / exp 1)
    (R : StaticRemainder u a e D B) (b : Band) :
    magBand (staticJet u e d) b * magBand (staticError u e d) b ≤
      ((8+16*L)*B*phi D (Estatic u e d)) / bandFreq b^4 := by
  have hk := bandFreq_pos b
  have hl := h.pos
  refine (mul_le_mul (jet_mag M h hd b) (R d hd b)
    (magBand_nonneg _ _) (by positivity)).trans_eq ?_
  rw [← static_modulus M h hd hu]
  field_simp

#print axioms static_split
#print axioms penalty_product
#print axioms error_product
end ADM.Quantum.Osgood
