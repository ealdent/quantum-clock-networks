import ConeSignProjection

/-! # A strict orientation test on the whole complex ray or its modulus -/
noncomputable section
namespace ADM.Cone.KG.Sign
open MeasureTheory Set
set_option maxHeartbeats 1150000

variable {g : ℝ → ℂ} {P : Field} {L : ℂ →L[ℝ] ℝ} {v B R : ℝ} {c : ℂ}

/-- The projected difference has a definite sign at some point and
dominates the square of the correction to the direct signal. -/
theorem gap (hv : 0 < v) (hp : ContDiff ℝ 1 P) (hg : ContDiff ℝ 2 g)
    (he : RightEdge g B) (hR : 0 < R) (hpos : Positive g)
    (hL : Aligned L P) (hc : 0 < L (-(c/(v:ℂ)))) :
    ∃ a, ‖wave v c P g (a+R,a) - g a / 2‖^2 <
      ‖g a‖ * L (wave v c P g (a,a+R) - wave v c P g (a+R,a)) := by
  obtain ⟨M,hM,hpM⟩ := bounded hp.continuous (B-1) (B+R)
  obtain ⟨K,hK,hcorr⟩ := uniform_correction v c hp.continuous hg hM hR.le
  have hd : 0 < K^2+2*M*K*R := by positivity
  obtain ⟨a,t,ha,haB,_,ht,h⟩ := tips he hg.continuous hR (div_pos hc hd)
  have incl : Icc a (a+R) ⊆ Icc (B-1) (B+R) := Icc_subset_Icc ha (add_le_add_right haB R)
  have hpm : Bound a (a+R) M P := fun x hx y hy => hpM x (incl hx) y (incl hy)
  have hs := hcorr a hpm
  have hdiff := difference_lower hv c hp hg hL hpos h hM (mul_pos hK h.W).le hpm hs
  rw [add_sub_cancel_left] at hdiff
  have hlt := mul_lt_mul_of_pos_right ((lt_div_iff₀' hd).mp ht) h.G
  have hsmall := mul_le_mul_of_nonneg_left h.small (sq_nonneg K)
  have h0 : K^2 * weight g a (a+R) <
      ‖g a‖ * (L (-(c/(v:ℂ))) - 2*M*K*R*(t-a)) := by linarith only [hlt,hsmall]
  refine ⟨a, lt_of_le_of_lt (pow_le_pow_left₀ (norm_nonneg _) (h.corners hs).1 2) ?_⟩
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hdiff (norm_nonneg _))
  linarith only [mul_lt_mul_of_pos_right h0 h.W]

theorem no_multiple (hv : 0 < v) (hp : ContDiff ℝ 1 P) (hg : ContDiff ℝ 2 g)
    (he : RightEdge g B) (hR : 0 < R) (hpos : Positive g)
    (hL : Aligned L P) (hc : 0 < L (-(c/(v:ℂ)))) (z : ℂ) :
    ¬ ∀ a, wave v c P g (a+R,a) = z * wave v c P g (a,a+R) := by
  intro hz
  have hu := ratio_one v c hp.continuous hg he hR id (fun _ => rfl) (fun _ _ => le_rfl) hz
  obtain ⟨a,ha⟩ := gap hv hp hg he hR hpos hL hc
  rw [hz, hu, one_mul, sub_self, map_zero, mul_zero] at ha
  exact (not_lt.mpr (sq_nonneg _)) ha

private theorem norm_cmp {x y : ℂ} {d : ℝ}
    (h : ‖x - (d:ℂ) / 2‖^2 < d * (y-x).re) : ‖x‖ < ‖y‖ := by
  have e : ‖y‖^2 - ‖x‖^2 = d*(y-x).re +
      ‖y - (d:ℂ) / 2‖^2 - ‖x - (d:ℂ) / 2‖^2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  by_contra! hy
  linarith only [h,e,sq_nonneg ‖y - (d:ℂ)/2‖,pow_le_pow_left₀ (norm_nonneg _) hy 2]

theorem norm_lt (hv : 0 < v) (hp : ContDiff ℝ 1 P) (hg : ContDiff ℝ 2 g)
    (he : RightEdge g B) (hR : 0 < R) (hpos : Positive g)
    (hL : Aligned Complex.reCLM P) (hc : 0 < (-(c/(v:ℂ))).re) :
    ∃ a, ‖wave v c P g (a+R,a)‖ < ‖wave v c P g (a,a+R)‖ := by
  obtain ⟨a,ha⟩ := gap (c := c) hv hp hg he hR hpos hL hc
  refine ⟨a, norm_cmp (d := ‖g a‖) ?_⟩
  rw [← hpos a]
  exact ha

theorem no_norm_multiple (hv : 0 < v) (hp : ContDiff ℝ 1 P) (hg : ContDiff ℝ 2 g)
    (he : RightEdge g B) (hR : 0 < R) (hpos : Positive g)
    (hL : Aligned Complex.reCLM P) (hc : 0 < (-(c/(v:ℂ))).re) (z : ℝ) :
    ¬ ∀ a, ‖wave v c P g (a+R,a)‖ = z * ‖wave v c P g (a,a+R)‖ := by
  intro hz
  have hu : (z:ℂ) = 1 := by
    apply ratio_one v c hp.continuous hg he hR (fun u => (‖u‖ : ℂ))
    · intro u
      simp
    · intro x y
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact abs_norm_sub_norm_le x y
    · intro a
      rw [hz a, Complex.ofReal_mul]
  have hz1 : z = 1 := by exact_mod_cast hu
  obtain ⟨a,ha⟩ := norm_lt (c := c) hv hp hg he hR hpos hL hc
  exact ha.ne (by rw [hz a, hz1, one_mul])

#print axioms gap
#print axioms no_multiple
#print axioms norm_lt
#print axioms no_norm_multiple
end ADM.Cone.KG.Sign
