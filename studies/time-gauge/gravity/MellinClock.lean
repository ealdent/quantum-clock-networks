import MellinClockBase

/-! The Mellin insertion is the evaluated excited polynomial section,
including the real oscillator amplitude in the change of coordinates. -/
noncomputable section
namespace ADM.Quantum.Response.Mellin
open TorusSpace Wheeler HJ Retarded
open HalfFock.Oscillator (amp sinProfile cosProfile sin_eval cos_eval)
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1200000

open HalfFock (B)
open HalfFock.Oscillator (spin spin_lit)
open HalfFock.Oscillator.Profile (onCore spin_field)
variable {z : Q} {m c : ℝ}

theorem level_field (m c : ℝ) (hz : ShapeTime.Regular z) :
    Moving.level m c ShapeTime.reference z =
      HalfFock.field (cosProfile (angle m (rateH c) z) * ShapeTime.reference z) +
      Complex.I • HalfFock.field (sinProfile (angle m (rateH c) z) * ShapeTime.reference z) := by
  have hs (L : R) : spin L 1 = 1 := spin_lit L 1
  rw [Moving.level,Moving.sectionP,onCore,Moving.elapsed _ hz,map_add,hs,spin_field,
    neg_one_smul,add_comm (1:HalfFock.P),add_neg_cancel_right]
  rfl

theorem amp_positive (hm : 0 < m) : 0 < amp m :=
  Real.sqrt_pos.mpr (HalfFock.Oscillator.floor_pos hm)

theorem mean_field (hm : 0 < m) (z : Q) (f : R) :
    mean (asComplex (f * (sigma z * phi z))) = (amp m : ℂ) * B f (coordinate m z) := by
  rw [mean_real,coordinate,HalfFock.B_smul,Complex.ofReal_inv,← mul_assoc (amp m : ℂ),
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (amp_positive hm).ne'),one_mul]
  rfl

theorem value_level (hm : 0 < m) (hc : c ≠ 0) (hz : ShapeTime.Regular z) :
    value m (rateH c) z =
      (amp m : ℂ) * (Moving.level m c ShapeTime.reference z).val (coordinate m z) := by
  have hr : rateH c ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hc) (by norm_num)
  let a := cosProfile (angle m (rateH c) z) * ShapeTime.reference z
  let b := sinProfile (angle m (rateH c) z) * ShapeTime.reference z
  have h : rotating m (rateH c) z = asComplex (a * (sigma z * phi z)) +
      Complex.I • asComplex (b * (sigma z * phi z)) := by
    apply ContinuousMap.ext
    intro x
    simp only [rotating,ContinuousMap.mul_apply,ContinuousMap.add_apply,ContinuousMap.smul_apply,
      smul_eq_mul,asComplex_apply,a,b,map_mul,Complex.ofReal_mul]
    ring
  rw [value_rotating m hr hz,h,map_add,map_smul,smul_eq_mul,mean_field hm,mean_field hm,
    level_field m c hz]
  change (amp m : ℂ) * B a (coordinate m z) + Complex.I *
      ((amp m : ℂ) * B b (coordinate m z)) =
    (amp m : ℂ) * (B a (coordinate m z) + Complex.I * B b (coordinate m z))
  ring

theorem fixed_regular (hz : ShapeTime.Regular z) (p : R) : ShapeTime.Regular (fixed z p) := by
  intro x
  rw [ShapeTime.fourth_metric (y:=fixed z p) (z:=z) rfl]
  exact hz x

theorem fixed_reference (z : Q) (p : R) :
    ShapeTime.reference (fixed z p) = ShapeTime.reference z := by
  rw [ShapeTime.reference,ShapeTime.reference,ShapeTime.fourth_metric (y:=fixed z p) (z:=z) rfl]

theorem fixed_level (m c : ℝ) (z : Q) (p : R) :
    Moving.level m c ShapeTime.reference (fixed z p) = Moving.level m c ShapeTime.reference z := by
  rw [Moving.level,Moving.level,Moving.sectionP,Moving.sectionP,fixed_reference,fixed_sigma]

theorem value_full (hm : 0 < m) (hc : c ≠ 0) (hz : ShapeTime.Regular z) (h : R) :
    value m (rateH c) (fixed z (amp m • (nu z * h))) =
      (amp m : ℂ) * (Moving.level m c ShapeTime.reference z).val h := by
  rw [value_level hm hc (fixed_regular hz _),coordinate_full hm,fixed_level]

theorem value_nonzero (hm : 0 < m) (hc : c ≠ 0) (hz : ShapeTime.Regular z) :
    ∃ p : R, value m (rateH c) (fixed z p) ≠ 0 := by
  by_contra! h
  have he : Moving.level m c ShapeTime.reference z = 0 := by
    apply Subtype.ext
    funext u
    have e := value_full hm hc hz u
    rw [h] at e
    exact (mul_eq_zero.mp e.symm).resolve_left (Complex.ofReal_ne_zero.mpr (amp_positive hm).ne')
  have hn := Moving.level_ne (U:=ShapeTime.reference) m c (ShapeTime.reference_pos hz)
  rw [he,map_zero] at hn
  exact hn rfl

#print axioms level_field
#print axioms value_level
#print axioms value_full
#print axioms value_nonzero
end ADM.Quantum.Response.Mellin
