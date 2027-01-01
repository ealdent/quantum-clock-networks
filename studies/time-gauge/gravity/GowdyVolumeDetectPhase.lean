import GowdyVolumeTightBase

/-! # Resolving a reciprocal phase by a momentum translation

For each fixed annulus a sufficiently small positive translation
detects all reciprocal actions in a bounded interval. The lower
bound is linear in the absolute action, for either sign. -/

noncomputable section
namespace ADM.Gowdy.VolumeDetect
open Filter History MeasureTheory Set VolumeTrace VolumeFlow VolumeEscape
open VolumeSubtract (run run_ae)
open VolumeTight (TightPosition)
open Weyl (phase)
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1100000
set_option maxRecDepth 3200

theorem phase_upper (a : ℝ) : ‖phase a - 1‖ ≤ |a| := by
  have hd (r : ℝ) : HasDerivAt phase (phase r * Complex.I) r := by
    simpa only [phase,Complex.ofReal_one,one_mul] using
      ((((hasDerivAt_id' r).ofReal_comp).mul_const Complex.I).cexp)
  have hn (r : ℝ) : ‖phase r * Complex.I‖ ≤ 1 := by
    rw [norm_mul,Weyl.phase_norm,Complex.norm_I,one_mul]
  have h : ‖phase a - phase 0‖ ≤ 1 * ‖a-0‖ :=
    convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r _ => (hd r).hasDerivWithinAt) (fun r _ => hn r) (mem_univ 0) (mem_univ a)
  simpa only [Weyl.phase_zero,one_mul,sub_zero,Real.norm_eq_abs] using h

theorem phase_lower {a : ℝ} (ha : |a| ≤ 1/2) : |a|/2 ≤ ‖phase a - 1‖ := by
  let z := (a:ℂ) * Complex.I
  have hz : ‖z‖ = |a| := by
    rw [show z = (a:ℂ) * Complex.I from rfl,norm_mul,Complex.norm_I,mul_one,
      Complex.norm_real,Real.norm_eq_abs]
  have hr := Complex.norm_exp_sub_one_sub_id_le (x := z) (by rw [hz]; linarith)
  have ht := norm_sub_norm_le z (Complex.exp z - 1)
  rw [norm_sub_rev z,hz] at ht
  rw [hz] at hr
  change |a|/2 ≤ ‖Complex.exp z - 1‖
  nlinarith only [ht,hr,ha,abs_nonneg a]

theorem phase_gap {a b : ℝ} (h : |a-b| ≤ 1/2) :
    |a-b|/2 ≤ ‖phase a - phase b‖ := by
  have he : phase a - phase b = (phase (a-b) - 1) * phase b := by
    rw [sub_mul,one_mul,← Weyl.phase_add,sub_add_cancel]
  rw [he,norm_mul,Weyl.phase_norm,mul_one]
  exact phase_lower h

theorem translation {d R M : ℝ} (hd : 0 < d) (hR : 0 < R) (hM : 0 < M) :
    ∃ p C : ℝ, 0 < p ∧ 0 < C ∧ ∀ t : ℝ, |t| ≤ M → ∀ k : ℝ, d ≤ |k| → |k| ≤ R →
      C * |t| ≤ ‖phase (-t/k) - phase (-t/(k+p))‖ := by
  let p := min (d/2) (d^2/(4*M))
  have hp : 0 < p := by unfold p; positivity
  have hp₁ : p ≤ d/2 := min_le_left _ _
  have hp₂ : p*(4*M) ≤ d^2 := (le_div_iff₀ (by positivity : 0 < 4*M)).mp (min_le_right _ _)
  refine ⟨p,p/(R*(R+p))/2,hp,by positivity,?_⟩
  intro t ht k hl hu
  have hg : d/2 ≤ |k+p| := by
    have h := abs_sub_abs_le_abs_sub k (-p)
    rw [sub_neg_eq_add,abs_neg,abs_of_pos hp] at h
    linarith
  have hu' : |k+p| ≤ R+p := by
    simpa only [abs_of_pos hp] using (abs_add_le k p).trans (add_le_add hu le_rfl)
  have hk := hd.trans_le hl
  have hkp := (half_pos hd).trans_le hg
  have he : |-t/k - -t/(k+p)| = |t| * p / (|k| * |k+p|) := by
    have he' : -t/k - -t/(k+p) = (-t)*p/(k*(k+p)) := by
      have h₁ := abs_pos.mp hk
      have h₂ := abs_pos.mp hkp
      field_simp
      ring
    rw [he',abs_div,abs_mul,abs_neg,abs_of_pos hp,abs_mul]
  have hs : |-t/k - -t/(k+p)| ≤ 1/2 := by
    rw [he,div_le_iff₀ (mul_pos hk hkp)]
    have h₁ := mul_le_mul hl hg (half_pos hd).le hk.le
    have h₂ := mul_le_mul_of_nonneg_right ht hp.le
    linarith
  refine le_trans ?_ (phase_gap hs)
  rw [he,show p/(R*(R+p))/2*|t| = |t| * p/(R*(R+p))/2 by ring]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_left (by positivity)
    (mul_pos hk hkp) (mul_le_mul hu hu' hkp.le hR.le)) (by norm_num)

#print axioms phase_upper
#print axioms phase_lower
#print axioms phase_gap
#print axioms translation

end ADM.Gowdy.VolumeDetect
