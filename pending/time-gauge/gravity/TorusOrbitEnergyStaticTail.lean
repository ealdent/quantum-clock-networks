import TorusOrbitEnergyStaticSlope

/-! # The analytic high-frequency tail and the sharp logarithmic loss -/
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

def tailPrice (a : ℝ) := (Nat.factorial 8 : ℝ) * a^2

theorem tailPrice_nn (a : ℝ) : 0 ≤ tailPrice a := by unfold tailPrice; positivity

theorem weighted_tail (hd : 1 ≤ D) (he : 0 < E)
    (i : Index) (w : ℝ) (hw : |w| ≤ exp (-(K i))*a) (hh : lossLog D E ≤ K i) :
    (K i ^ 2 * w)^2 ≤ tailPrice a * E * (1 / loss i) := by
  have h := exponential_cost (show (0:ℝ) < 1 by norm_num) 8 (K_pos i)
  rw [one_mul,one_pow,div_one] at h
  have hf := log_high hd he hh
  have hk := K_pos i
  rw [mul_pow,← sq_abs w]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg w) hw 2)
    (sq_nonneg (K i ^ 2))).trans ?_
  rw [tailPrice,loss,← mul_div_assoc,le_div_iff₀ (by positivity)]
  calc
    _ = (K i ^ 8 * exp (-(K i))) * a^2 * exp (-(K i)) := by ring
    _ ≤ _ := by
      rw [mul_one]
      exact mul_le_mul (mul_le_mul_of_nonneg_right h (sq_nonneg a)) hf
        (Real.exp_pos _).le (by positivity)

theorem static_wave_tail (M : Margin u a e) (h : StaticBounds u a e L)
    (hd : d ∈ domain s a) (hD : 1 ≤ D) (i : Index) :
    (K i^2 * coefficient (perturb e d).2.1.2 i)^2 ≤
      lossLog D (Estatic u e d)^2 * (K i * coefficient (perturb e d).2.1.2 i)^2 +
        tailPrice a * Estatic u e d * (1/loss i) := by
  have hs := E_pos M h hd
  have htb := tailPrice_nn a
  have hi := loss_pos i
  rcases hs.eq_or_lt with he|he
  · have hv := (wave_mass (perturb e d).2.1 i).trans (static_position_mass M h hd)
    rw [← he,mul_zero] at hv
    have hz := sq_eq_zero_iff.mp (le_antisymm hv (sq_nonneg _))
    simp [hz,← he]
  rcases le_total (K i) (lossLog D (Estatic u e d)) with hl|hl
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    rw [show (K i^2 * coefficient (perturb e d).2.1.2 i)^2 =
      K i^2 * (K i * coefficient (perturb e d).2.1.2 i)^2 by ring]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (K_pos i).le hl 2) (sq_nonneg _)
  exact (weighted_tail hD he i _ (static_parameter hd e i) hl).trans
    (le_add_of_nonneg_left (by positivity))


def tailTotal (a : ℝ) := tailPrice a * ∑' i : Index, 1/loss i

theorem tailTotal_nn (a : ℝ) : 0 ≤ tailTotal a := mul_nonneg (tailPrice_nn a)
  (tsum_nonneg fun i => div_nonneg zero_le_one (loss_pos i).le)

theorem static_curve (M : Margin u a e) (h : StaticBounds u a e L)
    (hd : d ∈ domain s a) (hD : 1 ≤ D) :
    modalCurve (perturb e d).2.1 ≤
      (L+tailTotal a)*Estatic u e d * lossLog D (Estatic u e d)^2 := by
  let E := Estatic u e d
  let x := (perturb e d).2.1
  let W := lossLog D E
  have hb := (slope_sum x).mul_left (W^2)
  have ht := LatticeAtlas.reciprocal_sum.mul_left (tailPrice a * E)
  have hs := Summable.of_nonneg_of_le (fun i => sq_nonneg ((K i)^2*coefficient x.2 i))
    (static_wave_tail M h hd hD) (hb.add ht)
  refine (hs.tsum_le_tsum (static_wave_tail M h hd hD) (hb.add ht)).trans ?_
  rw [hb.tsum_add ht,tsum_mul_left,tsum_mul_left,← stiffness_value,← modalSlope]
  have he : 0 ≤ E := E_pos M h hd
  have hy := mul_le_mul_of_nonneg_left (static_slope M h hd) (sq_nonneg W)
  have hz := le_mul_of_one_le_right (mul_nonneg (tailTotal_nn a) he)
    (one_le_pow₀ (lossLog_one D E) (n:=2))
  refine (add_le_add hy (le_trans (le_of_eq ?_) hz)).trans_eq ?_
  · rw [tailTotal]
    ring
  · unfold W E
    ring

#print axioms static_curve
#print axioms weighted_tail
#print axioms static_wave_tail
end ADM.Quantum.Osgood
