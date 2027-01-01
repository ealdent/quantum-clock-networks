import ModularTime.AreaRapidity
import ModularTime.AreaPrice

/-! How a common unknown log gain affects mixtures of label
separations. The two mixture weights below may sum to less than
one. Such a sum is needed for a root mean square separation. -/
noncomputable section
namespace ModularTime.Gowdy.Shared
open Real Finset Cov Set
set_option maxHeartbeats 1150000

variable {x y z a b t d h H : ℝ}

theorem supporting {f g : ℝ → ℝ}
    (hd : ∀ v ∈ Icc (0:ℝ) H, HasDerivAt f (g v) v)
    (hg : MonotoneOn g (Icc 0 H)) (hx : x ∈ Icc 0 H) (hy : y ∈ Icc 0 H) :
    f x + g x*(y-x) ≤ f y := by
  have sec (v w : ℝ) (hv : 0 ≤ v) (hw : w ≤ H) (h : v < w) :=
    exists_hasDerivAt_eq_slope f g h
      (fun q hq => (hd q ⟨hv.trans hq.1,hq.2.trans hw⟩).continuousAt.continuousWithinAt)
      (fun q hq => hd q ⟨hv.trans hq.1.le,hq.2.le.trans hw⟩)
  rcases lt_trichotomy x y with ht|ht|ht
  · obtain ⟨c,hc,he⟩ := sec x y hx.1 hy.2 ht
    have hh := hg hx ⟨hx.1.trans hc.1.le,hc.2.le.trans hy.2⟩ hc.1.le
    rw [he,le_div_iff₀ (sub_pos.mpr ht)] at hh
    linarith only [hh]
  · simp [ht]
  · obtain ⟨c,hc,he⟩ := sec y x hy.1 hx.2 ht
    have hh := hg ⟨hy.1.trans hc.1.le,hc.2.le.trans hx.2⟩ hx hc.2.le
    rw [he,div_le_iff₀ (sub_pos.mpr ht)] at hh
    linarith only [hh]

theorem mix {f g : ℝ → ℝ} (hd : ∀ v ∈ Icc (0:ℝ) H, HasDerivAt f (g v) v)
    (hg : MonotoneOn g (Icc 0 H)) (h0 : f 0 = 0)
    (hx : x ∈ Icc 0 H) (hy : y ∈ Icc 0 H)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b ≤ 1) :
    f (a*x+b*y) ≤ a*f x+b*f y := by
  have hH := hx.1.trans hx.2
  have h : a*x+b*y ∈ Icc (0:ℝ) H := by
    refine ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),?_⟩
    linarith only [mul_le_mul_of_nonneg_left hx.2 ha,mul_le_mul_of_nonneg_left hy.2 hb,
      mul_le_mul_of_nonneg_right hs hH]
  have hz := supporting hd hg h (show (0:ℝ) ∈ Icc 0 H from ⟨le_rfl,hH⟩)
  rw [h0] at hz
  linarith only [mul_le_mul_of_nonneg_left (supporting hd hg h hx) ha,
    mul_le_mul_of_nonneg_left (supporting hd hg h hy) hb,
    mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr hs)]

theorem root_mix (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b ≤ 1) :
    rootGap (a*x+b*y) ≤ a*rootGap x + b*rootGap y := by
  have hd (v : ℝ) (_ : v ∈ Icc 0 (x+y)) :
      HasDerivAt rootGap (cosh (v/4)/2) v := by
    convert ((hasDerivAt_id' v).div_const 4).sinh.const_mul 2 using 1
    ring
  have hm : MonotoneOn (fun v => cosh (v/4)/2) (Icc (0:ℝ) (x+y)) := by
    intro u hu v hv huv
    apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℝ) ≤ 2)
    rw [Real.cosh_le_cosh,abs_of_nonneg (div_nonneg hu.1 (by norm_num)),
      abs_of_nonneg (div_nonneg hv.1 (by norm_num))]
    exact div_le_div_of_nonneg_right huv (by norm_num)
  exact mix hd hm (by simp [rootGap]) ⟨hx,by linarith⟩ ⟨hy,by linarith⟩ ha hb hs

theorem clipped_mix (hh : 0 ≤ h) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b ≤ 1) :
    rootGap (box |a*x+b*y| h) ≤ a*rootGap (box |x| h)+b*rootGap (box |y| h) := by
  have hx : 0 ≤ box |x| h := le_max_right _ _
  have hy : 0 ≤ box |y| h := le_max_right _ _
  refine le_trans ?_ (root_mix hx hy ha hb hs)
  unfold rootGap
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  apply Real.sinh_le_sinh.mpr
  apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℝ) ≤ 4)
  refine max_le ?_ (add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy))
  have hu := abs_add_le (a*x) (b*y)
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb] at hu
  unfold box
  linarith only [hu,mul_le_mul_of_nonneg_left (le_max_left (|x|-h) 0) ha,
    mul_le_mul_of_nonneg_left (le_max_left (|y|-h) 0) hb,mul_le_mul_of_nonneg_right hs hh]

theorem rms_bound {u v : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hd : 0 < d)
    (he : d^2 = (1-t)*x^2+t*y^2) :
    ((1-t)*x/d*u + t*y/d*v)^2 ≤ (1-t)*u^2+t*v^2 := by
  have hp := mul_nonneg (sub_nonneg.mpr ht.2) ht.1
  field_simp
  linarith only [mul_nonneg hp (sq_nonneg (x*v-y*u)),
    congrArg (fun z => z*((1-t)*u^2+t*v^2)) he]

theorem rms_weights (ht : t ∈ Icc (0:ℝ) 1) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hd : 0 < d) (he : d^2 = (1-t)*x^2+t*y^2) :
    let a := (1-t)*x/d
    let b := t*y/d
    0 ≤ a ∧ 0 ≤ b ∧ a+b ≤ 1 ∧ a*x+b*y = d := by
  intro a b
  have h := rms_bound (u:=1) (v:=1) ht hd he
  simp only [mul_one,one_pow,sub_add_cancel] at h
  refine ⟨div_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hx) hd.le,
    div_nonneg (mul_nonneg ht.1 hy) hd.le,?_,?_⟩
  · exact le_of_sq_le_sq (by simpa using h) zero_le_one
  · unfold a b
    field_simp
    linarith only [he]

end ModularTime.Gowdy.Shared
