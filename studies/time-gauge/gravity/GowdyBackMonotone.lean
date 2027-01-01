import GowdyBackSample

/-! # Distinguishing the mean geometry at different areal times

A polynomial coefficient test responds strictly monotonically whenever
at least one traveling pair is retained. This is an algebraic separation
result on the physical domain, without a probability interpretation.
-/
noncomputable section
namespace ADM.Gowdy.Back
open MeasureTheory Set Filter
open scoped Interval Topology ContDiff
set_option maxHeartbeats 1000000

namespace Polynomial
open MvPolynomial
variable {ι : Type*} [Fintype ι] (B : Frame ι)

def response (t : ℝ) := contrast ((B.packet q p).meanChange t)
def slope (t : ℝ) := contrast (B.energyAt q p t)

theorem slope_eq (t : ℝ) :
    slope B t = (t/2) * ∑ i, (((mode (B.freq i) 1 0).p t / t)^2 +
      (B.weight i)^2 * (mode (B.freq i) 1 0).q t ^ 2) := by
  have shift (i : ι) :
      (mode (B.freq (B.partner i)) 1 0).q t = (mode (B.freq i) 1 0).q t :=
    congrArg (fun n : ℕ => (mode n 1 0).q t) (B.same i)
  simp only [slope,Frame.energyAt,Frame.velocity,Frame.position,Frame.evolve,
    Frame.rotate,map_smul,map_add,map_sum,smul_eq_mul,contrast_sq,contrast_scaled,
    shift,B.skew,neg_sq,Finset.sum_add_distrib]

theorem slope_cont : ContinuousOn (slope B) (Ioi 0) := by
  simp_rw [funext (slope_eq B)]
  apply (continuousOn_id.div_const _).mul
  apply continuousOn_finset_sum
  intro i _
  have h := (mode (B.freq i) 1 0).smooth
  exact ((h.2.continuousOn.div continuousOn_id (fun _ hx => ne_of_gt hx)).pow 2).add
    (continuousOn_const.mul (h.1.continuousOn.pow 2))

theorem slope_pos (hb : ∃ i, B.weight i ≠ 0) {t : ℝ} (ht : 0 < t) : 0 < slope B t := by
  rw [slope_eq]
  apply mul_pos (by positivity)
  obtain ⟨i,hi⟩ := hb
  apply Finset.sum_pos' (fun j _ => by positivity)
  refine ⟨i,Finset.mem_univ _,?_⟩
  by_cases he : (mode (B.freq i) 1 0).q t = 0
  · have hp : (mode (B.freq i) 1 0).p t ≠ 0 := by
      intro e
      have h := mode_det (B.freq i) ht
      rw [e,he,zero_mul,zero_mul,sub_zero] at h
      exact zero_ne_one h
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (div_ne_zero hp ht.ne')) (by positivity)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (sq_pos_of_ne_zero hi) (sq_pos_of_ne_zero he))

theorem response_mono (hb : ∃ i, B.weight i ≠ 0) : StrictMonoOn (response B) (Ioi 0) := by
  intro s hs t ht hst
  have c {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : ContinuousOn (slope B) (uIcc u v) :=
    (slope_cont B).mono fun _ h => time_pos hu hv h
  have hpos : 0 < ∫ u in s..t, slope B u := intervalIntegral.integral_pos hst
    (by simpa only [uIcc_of_le hst.le] using c hs ht)
    (fun _ hu => (slope_pos B hb (lt_trans hs hu.1)).le)
    ⟨s,left_mem_Icc.mpr hst.le,slope_pos B hb hs⟩
  have e := intervalIntegral.integral_add_adjacent_intervals
    (μ := volume) (c zero_lt_one hs).intervalIntegrable (c hs ht).intervalIntegrable
  have hp : 0 < period⁻¹ := inv_pos.mpr (mul_pos (by norm_num) Real.pi_pos)
  rw [response,response,B.mean_energy q p _ hs,B.mean_energy q p _ ht]
  apply mul_lt_mul_of_pos_left _ hp
  change (∫ u in (1:ℝ)..s, slope B u) < ∫ u in (1:ℝ)..t, slope B u
  rw [← e]
  exact lt_add_of_pos_right _ hpos

/-- A scalar counterterm cannot identify two different observation times
even on the single physical vector 1. -/
theorem distinguish (hb : ∃ i, B.weight i ≠ 0) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hne : s ≠ t) (c : ℂ) :
    meanObservable B hs ⟨1,one_physical B⟩ - meanObservable B ht ⟨1,one_physical B⟩ ≠
      c • (⟨1,one_physical B⟩ : physical B) := by
  intro e
  have ha : ((B.packet q p).meanChange s - (B.packet q p).meanChange t) (1:Domain ι) =
      c • (1 : Domain ι) := congrArg Subtype.val e
  have h := annihilates ha
  rw [map_sub,sub_eq_zero] at h
  exact hne ((response_mono B hb).injOn hs ht h)

#print axioms slope_eq
#print axioms slope_pos
#print axioms response_mono
#print axioms distinguish
end Polynomial
end ADM.Gowdy.Back
