import Formal.ClockResidentAdjacent
import Formal.ClockResidentDepth
import Formal.ClockResidentAxes

/-! A calibration-free obstruction. No valid-row, source identity,
balance, preparation or low-energy hypothesis. A mask one bit away
has the opposite parity. A single-cell sign interchanges those parity
sectors. The second mask may be inferred from any disjoint registers. -/
noncomputable section
namespace ClockNetwork.Resident.Ring.Parity
open Finset StillGround ComplexConjugate
variable {n : ℕ}

def odd (b a : Mask n) := decide ((depth a + depth b) % 2 = 1)

theorem opposite (a b : Mask n) (i : Fin n) :
    odd b (StillGround.flip i a) = !odd b a := by
  cases h : a i
  · have := plus_one h
    apply Bool.eq_iff_iff.mpr
    simp [odd]
    omega
  · have := minus_one h
    apply Bool.eq_iff_iff.mpr
    simp [odd]
    omega

theorem needed (a b : Mask n) (h : Cell.One a b) : odd b a = true := by
  obtain ⟨i,rfl⟩ := h
  have t : odd a a = false := by simp [odd]; omega
  rw [show odd (StillGround.flip i a) a = odd a (StillGround.flip i a) by simp [odd,add_comm],
    opposite,t]
  rfl

abbrev V (n : ℕ) := Point n → ℂ

def cut (b : Mask n) (t : Bool) (f : V n) (z : Point n) :=
  if odd b z.1 = t then f z else 0

variable (s : Port n) (b : Mask n) (f : V n)

theorem split : Law.mass (cut b true f) + Law.mass (cut b false f) = Law.mass f := by
  rw [Law.mass,Law.mass,← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  cases h : odd b z.1 <;> simp [cut,h]

theorem changes (t : Bool) :
    s.O (cut b t f) = cut b (!t) (s.O f) := by
  funext z
  simp only [Port.O,cut,Port.target,opposite]
  cases odd b z.1 <;> cases t <;> simp

theorem moved (t : Bool) :
    Law.mass (s.O (cut b t f)) = Law.mass (cut b t f) := by
  apply Complex.ofReal_injective
  rw [← Law.norm,← Law.norm,s.symmetric,s.square]

theorem resolve (f g : V n) : Law.inner f g =
    Law.inner (cut b true f) (cut b true g) + Law.inner (cut b false f) (cut b false g) := by
  simp only [Law.inner,← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  cases h : odd b z.1 <;> simp [cut,h]

theorem swap (f g : V n) : (Law.inner f g).re = (Law.inner g f).re := by
  simp only [Law.inner,Complex.re_sum]
  refine sum_congr rfl fun z _ => ?_
  simp [Complex.mul_re,mul_comm]

theorem cross_term : (Law.inner f (s.O f)).re =
    ∑ z, cross (cut b true f z) (s.O (cut b false f) z) := by
  have h := resolve b f (s.O f)
  rw [show cut b true (s.O f) = _ from (changes s b f false).symm,
    show cut b false (s.O f) = _ from (changes s b f true).symm] at h
  rw [h,Complex.add_re,s.symmetric (cut b false f),swap _ (cut b true f)]
  simp only [Law.inner,Complex.re_sum,cross,sum_add_distrib,two_mul]

theorem estimate (x y : ℝ) :
    x*y*(Law.inner f (s.O f)).re ≤
      x^2*Law.mass (cut b true f) + y^2*Law.mass (cut b false f) := by
  rw [cross_term s b f,← moved s b f false,Law.mass,Law.mass,mul_sum,mul_sum,mul_sum,
    ← sum_add_distrib]
  exact sum_le_sum fun z _ => Trace.young _ _ x y

end ClockNetwork.Resident.Ring.Parity
