import TorusShortUniform

/-! # A quantitative inverse across the entire half-period -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Short
open Filter Set
open LatticeCharge (Site idx)
open TorusUnitary (Path)
open AntiWick.Infinite (AllMode AllOcc neutral physical component vacuum vacuum_unit)
open AntiWick (Invariant)
open AntiWick.Infinite.Packet (Localized scaled observable)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {u : Atlas s c}

def second (ν v : ℝ) := (1 - Real.sin (ν*v))/2
def sensitivity (ν : ℝ) := |ν| / Real.pi / 4

variable {ν r t : ℝ}

theorem sensitivity_pos (hn : ν ≠ 0) : 0 < sensitivity ν :=
  div_pos (div_pos (abs_pos.mpr hn) Real.pi_pos) (by norm_num)

theorem chord (hn : ν ≠ 0) (hr : r ∈ Icc 0 (halfPeriod ν)) (ht : t ∈ Icc 0 (halfPeriod ν)) :
    4*sensitivity ν * |r-t| ≤
      |fringe ν r - fringe ν t| + |second ν r - second ν t| := by
  let a := (ν*r+ν*t)/2
  let b := (ν*r-ν*t)/2
  have h1 : fringe ν r - fringe ν t = -(Real.sin a * Real.sin b) := by
    unfold fringe a b
    linear_combination (1/2) * Real.cos_sub_cos (ν*r) (ν*t)
  have h2 : second ν r - second ν t = -(Real.cos a * Real.sin b) := by
    unfold second a b
    linear_combination (-1/2) * Real.sin_sub_sin (ν*r) (ν*t)
  have hb : |b| = |ν| * |r-t|/2 := by
    rw [show b = ν*(r-t)/2 by unfold b; ring,abs_div,abs_mul,abs_of_pos (show (0:ℝ) < 2 from zero_lt_two)]
  have hu : |b| ≤ Real.pi/2 := by
    have hh : |r-t| ≤ halfPeriod ν :=
      abs_sub_le_iff.mpr ⟨(sub_le_self _ ht.1).trans hr.2,(sub_le_self _ hr.1).trans ht.2⟩
    have hm := mul_le_mul_of_nonneg_left hh (abs_nonneg ν)
    rw [halfPeriod,mul_div_cancel₀ _ (abs_ne_zero.mpr hn)] at hm
    rw [hb]; linarith
  have hz : 1 ≤ |Real.sin a| + |Real.cos a| := by
    nlinarith [Real.sin_sq_add_cos_sq a,sq_abs (Real.sin a),sq_abs (Real.cos a),
      mul_nonneg (abs_nonneg (Real.sin a)) (abs_nonneg (Real.cos a)),abs_nonneg (Real.sin a),
      abs_nonneg (Real.cos a)]
  rw [h1,h2,abs_neg,abs_neg,abs_mul,abs_mul,← add_mul]
  refine le_trans ?_ (le_mul_of_one_le_left (abs_nonneg _) hz)
  refine le_trans ?_ (Real.mul_abs_le_abs_sin hu)
  rw [hb,sensitivity]
  exact le_of_eq (by ring)

theorem transfer {f g : ℝ → ℝ} {J : Set ℝ} (hc : Convex ℝ J)
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    {b : ℝ} (he : ∀ v ∈ J, |deriv f v - deriv g v| ≤ b)
    (hr : r ∈ J) (ht : t ∈ J) : |g r - g t| ≤ |f r - f t| + b * |r-t| := by
  have hm : ∀ v ∈ J, ‖deriv (f-g) v‖ ≤ b := by
    intro v hv
    rw [deriv_sub (hf v) (hg v),Real.norm_eq_abs]
    exact he _ hv
  have h := hc.norm_image_sub_le_of_norm_deriv_le (fun v _ => (hf.sub hg) v) hm ht hr
  simp only [Pi.sub_apply,Real.norm_eq_abs] at h
  rw [show f r - g r - (f t - g t) = f r - f t - (g r - g t) by ring,abs_sub_comm] at h
  have hw := abs_sub_le (g r - g t) (f r - f t) 0
  rw [sub_zero,sub_zero] at hw
  linarith

#print axioms sensitivity_pos
#print axioms chord
#print axioms transfer

end ADM.Quantum.TorusAtlas.Clip.Short
