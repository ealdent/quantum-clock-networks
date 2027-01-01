import SignalInfo.Sharp.Curve
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Entropy along a line of distributions

A finite-outcome derivation of the integral used in the variance proof.
Adding the mass correction to each coordinate makes its derivative
nonnegative. It also gives the correct limit at zero for an outcome
that occurs only under the second distribution. -/
noncomputable section
namespace SignalRead.Sharp
open Finset MeasureTheory

def blend (p q t : ℝ) := (1-t)*p + t*q

def rateSlope (p q t : ℝ) := if p = 0 then q else t*(p-q)^2 / blend p q t

private def correctedRate (p q t : ℝ) := rel p (blend p q t) + t*(q-p)

variable {p q t : ℝ}

private theorem blend_pos (hp : 0 < p) (hq : 0 < q) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    0 < blend p q t := by
  rcases ht.1.eq_or_lt with h|h
  · simp [← h,blend,hp]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hp.le) (mul_pos h hq)

theorem slopeContinuous (hp : 0 ≤ p) (hq : 0 ≤ q) (s : q = 0 → p = 0) :
    ContinuousOn (rateSlope p q) (Set.uIcc 0 1) := by
  rw [Set.uIcc_of_le zero_le_one]
  unfold rateSlope
  by_cases z : p = 0
  · simp only [if_pos z]
    exact continuousOn_const
  simp only [if_neg z]
  exact ContinuousOn.div (by fun_prop) (by unfold blend; fun_prop)
    fun _ ht => (blend_pos (hp.lt_of_ne (Ne.symm z)) (hq.lt_of_ne (Ne.symm (mt s z))) ht).ne'

private theorem correctedDeriv (hp : 0 ≤ p) (hq : 0 ≤ q) (s : q = 0 → p = 0)
    (ht : t ∈ Set.uIcc (0:ℝ) 1) :
    HasDerivAt (correctedRate p q) (rateSlope p q t) t := by
  by_cases z : p = 0
  · unfold correctedRate
    simpa [z,rel,rateSlope] using (hasDerivAt_id' t).mul_const q
  rw [Set.uIcc_of_le zero_le_one] at ht
  have e := (blend_pos (hp.lt_of_ne (Ne.symm z)) (hq.lt_of_ne (Ne.symm (mt s z))) ht).ne'
  have d : HasDerivAt (blend p q) (-1*p+1*q) t :=
    (((hasDerivAt_id' t).const_sub 1).mul_const p).add ((hasDerivAt_id' t).mul_const q)
  convert (((d.log e).const_sub (Real.log p)).const_mul p).add
    ((hasDerivAt_id' t).mul_const (q-p)) using 1
  rw [rateSlope,if_neg z]
  field_simp
  unfold blend
  ring

theorem slopeIntegral (hp : 0 ≤ p) (hq : 0 ≤ q) (s : q = 0 → p = 0) :
    (∫ t in (0:ℝ)..1, rateSlope p q t) = rel p q + (q-p) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun _ h => correctedDeriv hp hq s h)
    (slopeContinuous hp hq s).intervalIntegrable]
  simp [correctedRate,blend,rel]

theorem slopeInterior (ht : 0 < t) :
    rateSlope p q t = t*(p-q)^2 / blend p q t := by
  by_cases z : p = 0
  · by_cases w : q = 0
    · simp [rateSlope,z,w]
    simp only [rateSlope,z,if_true,blend,mul_zero,zero_add,zero_sub,neg_sq]
    field_simp
  exact if_neg z

variable {E : Type} [Fintype E] {P Q : E → ℝ}

theorem slopeSumIntegral (hp : ∀ i, 0 ≤ P i) (hq : ∀ i, 0 ≤ Q i)
    (s : ∀ i, Q i = 0 → P i = 0) (sp : ∑ i, P i = 1) (sq : ∑ i, Q i = 1) :
    (∫ t in (0:ℝ)..1, ∑ i, rateSlope (P i) (Q i) t) = ∑ i, rel (P i) (Q i) := by
  have c : ContinuousOn (fun t => ∑ i, rateSlope (P i) (Q i) t) (Set.uIcc 0 1) :=
    continuousOn_finset_sum _ fun i _ => slopeContinuous (hp i) (hq i) (s i)
  have d (x : ℝ) (hx : x ∈ Set.uIcc (0:ℝ) 1) :
      HasDerivAt (fun t => ∑ i, correctedRate (P i) (Q i) t)
        (∑ i, rateSlope (P i) (Q i) x) x :=
    HasDerivAt.fun_sum fun i _ => correctedDeriv (hp i) (hq i) (s i) hx
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d c.intervalIntegrable]
  simp [correctedRate,blend,rel,sum_add_distrib,sum_sub_distrib,sp,sq]

/-- Continuous endpoint convention in the binary integral. At a = 1
and t = 0 the second summand is 1-m. -/
def binarySlope (a m t : ℝ) := rateSlope a m t + rateSlope (1-a) (1-m) t

variable {a m : ℝ}

theorem binarySlopeFormula (ha : a ∈ Set.Icc (0:ℝ) 1) (hm : m ∈ Set.Ioo (0:ℝ) 1)
    (ht : t ∈ Set.Ioc (0:ℝ) 1) :
    binarySlope a m t = t*(a-m)^2 / (blend a m t * (1-blend a m t)) := by
  have u : 0 < blend a m t := add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_nonneg.mpr ht.2) ha.1) (mul_pos ht.1 hm.1)
  have e : blend (1-a) (1-m) t = 1-blend a m t := by unfold blend; ring
  have v : 0 < 1-blend a m t := by
    rw [← e]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ha.2))
      (mul_pos ht.1 (sub_pos.mpr hm.2))
  rw [binarySlope,slopeInterior ht.1,slopeInterior ht.1,e]
  field_simp
  ring

theorem binarySlopeContinuous (ha : a ∈ Set.Icc (0:ℝ) 1) (hm : m ∈ Set.Ioo (0:ℝ) 1) :
    ContinuousOn (binarySlope a m) (Set.uIcc 0 1) :=
  (slopeContinuous ha.1 hm.1.le (fun h => (hm.1.ne' h).elim)).add
    (slopeContinuous (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hm.2.le)
      (fun h => ((sub_pos.mpr hm.2).ne' h).elim))

theorem binaryIntegral (ha : a ∈ Set.Icc (0:ℝ) 1) (hm : m ∈ Set.Ioo (0:ℝ) 1) :
    (∫ t in (0:ℝ)..1, binarySlope a m t) = rel a m + rel (1-a) (1-m) := by
  have c := slopeContinuous ha.1 hm.1.le (fun h => (hm.1.ne' h).elim)
  have d := slopeContinuous (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hm.2.le)
    (fun h => ((sub_pos.mpr hm.2).ne' h).elim)
  unfold binarySlope
  rw [intervalIntegral.integral_add c.intervalIntegrable d.intervalIntegrable,
    slopeIntegral ha.1 hm.1.le (fun h => (hm.1.ne' h).elim),
    slopeIntegral (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hm.2.le)
      (fun h => ((sub_pos.mpr hm.2).ne' h).elim)]
  ring

end SignalRead.Sharp
