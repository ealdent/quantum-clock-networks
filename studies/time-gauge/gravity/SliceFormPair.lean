import SliceSupport

/-! # Polarization of the pulse bound on the generator domain -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace GroupLaw
open MeasureTheory Pair
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {U : ℝ → Op E} {W R Y : Op E} {c δ r t a b : ℝ} {x y : E}

omit [CompleteSpace E] in
theorem Pulse.back (hw : Pulse W R) (x y : E) :
    ⟪x,R y⟫_ℂ = ⟪W x,y⟫_ℂ := by
  rw [← hw.inner x (R y),← ContinuousLinearMap.mul_apply,hw.right,
    ContinuousLinearMap.one_apply]

private theorem no_slope {p q k : ℝ} (h : ∀ a : ℝ, 2 * (a*p) ≤ k + 2 * (a*q)) : p = q := by
  by_contra hn
  have hn' : 2 * (p-q) ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr hn)
  let a := (k+1) / (2*(p-q))
  have hi : a * (2*(p-q)) = k+1 := div_mul_cancel₀ _ hn'
  linarith [h a]

theorem Balanced.linear (hu : GroupLaw U) (hl : Lower U c)
    (hb : Balanced U c W R) (hw : Pulse W R) (x y : ↥(domain U)) :
    (⟪energy U y - (c:ℂ) • y.val,W x.val⟫_ℂ).re =
      (⟪energy U x - (c:ℂ) • x.val,R y.val⟫_ℂ).re := by
  apply no_slope (k:=form U c x)
  intro a
  have h := hb.cross hu hl hw x ((a:ℂ) • y)
  rw [map_smul,Submodule.coe_smul_of_tower,smul_comm (c:ℂ) (a:ℂ),← smul_sub,
    inner_smul_left,Complex.conj_ofReal,Complex.re_ofReal_mul,map_smul,inner_smul_right,
    Complex.re_ofReal_mul] at h
  exact h

theorem Balanced.real_pair (hu : GroupLaw U) (hl : Lower U c)
    (hb : Balanced U c W R) (hw : Pulse W R) (x y : ↥(domain U)) :
    (⟪energy U y,W x.val⟫_ℂ).re = (⟪y.val,W (energy U x)⟫_ℂ).re := by
  have h := hb.linear hu hl hw x y
  rw [hw.back,map_sub,map_smul,← inner_conj_symm,Complex.conj_re,
    inner_sub_right,inner_sub_left,Complex.sub_re,Complex.sub_re,inner_smul_left,
    Complex.conj_ofReal,inner_smul_right] at h
  rw [← inner_conj_symm (energy U y) (W x.val),Complex.conj_re,
    ← inner_conj_symm y.val (W (energy U x)),Complex.conj_re]
  linarith

theorem Balanced.pair (hu : GroupLaw U) (hl : Lower U c)
    (hb : Balanced U c W R) (hw : Pulse W R) (x y : ↥(domain U)) :
    ⟪energy U y,W x.val⟫_ℂ = ⟪y.val,W (energy U x)⟫_ℂ := by
  apply Complex.ext (hb.real_pair hu hl hw x y)
  have h := hb.real_pair hu hl hw x (Complex.I • y)
  rw [map_smul,Submodule.coe_smul_of_tower,inner_smul_left,inner_smul_left,
    Complex.conj_I] at h
  simpa using h
#print axioms Pulse.back
#print axioms Balanced.linear
#print axioms Balanced.real_pair
#print axioms Balanced.pair

end GroupLaw

end ADM.Slice
