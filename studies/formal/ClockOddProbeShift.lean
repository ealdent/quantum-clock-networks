import Formal.ClockOddProbeFirst

/-!
The first different moment fixes the leading complex difference of the two overlaps at every nonzero signed multiple of a shrinking step.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddProbe
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open OddLag (moment First mass)
open OddPeak (cosLevels harmonicSum Quiet)
open Real (cos sin arccos)
open scoped Real ComplexConjugate
open Filter Topology
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {p f θ : X → ℝ} {q g φ : Y → ℝ}
variable {k j n m : ℕ} {R : ℝ}
open UnitaryClock (Model)
variable {U : Mat X} {C : Model U} {x y : X → ℂ}
variable {a t : ℝ} {z w : ℂ}

def coeff (p f : X → ℝ) (q g : Y → ℝ) (n : ℕ) :=
  (((OddLag.moment p f n - OddLag.moment q g n)/n.factorial:ℝ):ℂ) * Complex.I^n

theorem nonzero (h : Mismatch p f q g n) : coeff p f q g n ≠ 0 := by
  apply mul_ne_zero _ (pow_ne_zero _ Complex.I_ne_zero)
  exact Complex.ofReal_ne_zero.mpr (div_ne_zero (sub_ne_zero.mpr h.differs)
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))

theorem difference (h : Mismatch p f q g n) (t : ℝ) :
    OddPower.polynomial p f n t - OddPower.polynomial q g n t =
      coeff p f q g n * (t:ℂ)^n := by
  rw [OddPower.terms,OddPower.terms,← sum_sub_distrib,sum_range_succ]
  have b : ∑ i ∈ Finset.range n, (OddPower.term p f t i - OddPower.term q g t i) = 0 := by
    apply sum_eq_zero
    intro i e
    rw [OddPower.term,OddPower.term,h.lower _ (mem_range.mp e),sub_self]
  rw [b,zero_add,OddPower.term,OddPower.term,coeff]
  push_cast
  ring

def delta (p f : X → ℝ) (q g : Y → ℝ) (n : ℕ) (a t : ℝ) :=
  (OddLag.wave p f (a*t) - OddLag.wave q g (a*t)) / (t:ℂ)^n

theorem leading (h : Mismatch p f q g n) (b : a ≠ 0) :
    Tendsto (delta p f q g n a) (𝓝[>] 0) (𝓝 (coeff p f q g n * (a:ℂ)^n)) := by
  have v : Tendsto (fun t : ℝ => a*t) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id (x:=𝓝 (0:ℝ))).mono_left
      (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))).const_mul a
  have w := (((OddPower.error p f n).sub (OddPower.error q g n)).comp v).mul_const ((a:ℂ)^n)
  have j := w.add_const (coeff p f q g n * (a:ℂ)^n)
  rw [sub_zero,zero_mul,zero_add] at j
  refine j.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t r
  have z : 0 < t := r
  have e := difference h (a*t)
  rw [sub_eq_iff_eq_add,Complex.ofReal_mul,mul_pow] at e
  simp only [delta,Function.comp_apply,e,Complex.ofReal_mul,mul_pow]
  have s := Complex.ofReal_ne_zero.mpr b
  have l := Complex.ofReal_ne_zero.mpr z.ne'
  field_simp
  ring

end ClockNetwork.OddProbe
