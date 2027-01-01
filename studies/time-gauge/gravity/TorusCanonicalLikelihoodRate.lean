import TorusCanonicalLikelihoodFloor

/-! # A rate bound for the two-frequency scan in log scale -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
open ADM.Slice.Tidal
open Smear (Profile)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open Fock.Lift (Reserve)
open HJ.Flow (hubble)
open Measurement (epoch)
open Pair.Sample (ev yes no ev_real)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1400000
variable {E : Fock.Lift.Scheme} {s c a ε δ : ℝ} {u : Atlas s c} {b : Slot} {p : Profile δ}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
variable (P : Apparatus ρ w D) (S : Scan p b)

private theorem cos_bound (t r : ℝ) : |Real.cos t - Real.cos r| ≤ |t - r| := by
  have hd (x : ℝ) (_ : x ∈ (Set.univ : Set ℝ)) : ‖deriv Real.cos x‖ ≤ 1 := by
    rw [(Real.hasDerivAt_cos x).deriv,Real.norm_eq_abs,abs_neg]
    exact Real.abs_sin_le_one x
  have h := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (Real.hasDerivAt_cos x).differentiableAt) hd (mem_univ r) (mem_univ t)
  simpa only [Real.norm_eq_abs,one_mul] using h

def Scan.phaseRate : ℝ := (2/3) * (|S.first.coupling| + |S.second.coupling| * √2)

theorem Scan.phaseRate_pos : 0 < S.phaseRate := by
  have hp := abs_pos.mpr S.first.coupling_ne
  unfold Scan.phaseRate
  positivity

theorem Scan.phase_bound (t r x y : ℝ) :
    |S.mean (S.position x y) t - S.mean (S.position x y) r| ≤ S.phaseRate * |t-r| := by
  rw [S.mean_eq,S.mean_eq,← mul_sub,add_sub_add_comm,← mul_sub,← mul_sub,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2/3),Scan.phaseRate,mul_assoc,add_mul,
    mul_assoc |S.second.coupling|]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (by norm_num)
  · rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((cos_bound _ _).trans ?_) (abs_nonneg _)
    rw [sub_sub_sub_cancel_right]
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ((cos_bound _ _).trans ?_) (abs_nonneg _)
  rw [sub_sub_sub_cancel_right,← mul_sub,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]

theorem Scan.site_bound (t r : ℝ) (i : Fin 4) :
    |S.mean (S.site i) t - S.mean (S.site i) r| ≤ S.phaseRate * |t-r| := by
  fin_cases i
  · exact S.phase_bound t r 0 0
  · exact S.phase_bound t r 0 π
  · exact S.phase_bound t r (π/2) (π/2)
  · exact S.phase_bound t r (π/2) (-(π/2))

theorem clock_bound (s : ℝ) (hc : c ≠ 0) (t r : Reading a) :
    |epoch s c t - epoch s c r| ≤ Real.exp (a-s) / |hubble c| * |t.val-r.val| := by
  have hd (x : ℝ) : HasDerivAt (epoch s c)
      ((1 / Real.exp (s+x)) * (1 / hubble c)) x := by
    have hp : HasDerivAt (Weyl.proper s c) (1 / hubble c) x :=
      ((hasDerivAt_id' x).const_add s).div_const (hubble c)
    have h := (HJ.Flow.DeSitter.eta_deriv c (Weyl.proper s c x)).comp x hp
    rw [Weyl.size_eq s x hc] at h
    exact h
  have hb (x : ℝ) (hx : x ∈ Icc (-a) a) :
      ‖deriv (epoch s c) x‖ ≤ Real.exp (a-s) / |hubble c| := by
    rw [(hd x).deriv,Real.norm_eq_abs,abs_mul,abs_div,abs_div,abs_one,
      abs_of_pos (Real.exp_pos _),one_div,← Real.exp_neg,mul_one_div]
    exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hx.1]))
      (abs_nonneg _)
  have h := (convex_Icc (-a) a).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (hd x).differentiableAt) hb (abs_le.mp r.property) (abs_le.mp t.property)
  simpa only [Real.norm_eq_abs] using h

def Scan.outcomeRate (s c a : ℝ) : ℝ :=
  (8 * rangeBound p b)⁻¹ * (S.phaseRate * (Real.exp (a-s) / |hubble c|))

theorem Scan.outcomeRate_pos (s a : ℝ) (hc : c ≠ 0) : 0 < S.outcomeRate s c a := by
  unfold Scan.outcomeRate
  exact mul_pos (inv_pos.mpr (mul_pos (by norm_num) (range_pos p b)))
    (mul_pos S.phaseRate_pos (div_pos (Real.exp_pos _) (abs_pos.mpr (Weyl.rate_ne hc))))

#print axioms Scan.site_bound
#print axioms clock_bound
#print axioms Scan.outcomeRate_pos

end ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum
