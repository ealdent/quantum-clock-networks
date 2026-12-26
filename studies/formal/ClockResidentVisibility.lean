import Formal.ClockResidentTwoSigns
import Formal.ClockResidentMarker

/-! A concrete imperfect flag witness. Its two amplitudes may multiply
any notebook wave, including the matched phase control. The visibility
factor is identical for the two signs. -/
noncomputable section
namespace ClockNetwork.Resident.Ring.Side
open Finset Trace ComplexConjugate
variable {m : ℕ} [NeZero m] (x y : ℝ) (f : Point (2*m) → ℂ)

def record : Joint m Bool := fun r z =>
  f z * if indicator z = r then (x:ℂ) else y

theorem preserves (h : x^2+y^2 = 1) : mass (record x y f) = Law.mass f := by
  rw [mass]
  unfold Law.mass
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  cases t : indicator z <;>
    simp [record,t,Complex.normSq_ofReal] <;> linear_combination Complex.normSq (f z) * h

theorem reports (A : RecordRule (2*m)) (h : Supported A f) :
    hits A (record x y f) decode = x^2 * Law.mass f := by
  rw [hits,total h,mul_sum]
  simp only [Fintype.sum_bool,← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun u _ => ?_
  have d (t : Bool) : indicator (row A (endAt e t,u)) = if t then e.1 else !e.1 :=
    label e u t
  cases p : e.1 <;>
    simp [amp,record,decode,p,d,weight,Complex.normSq_ofReal] <;> ring

theorem toggles (w : Point (2*m)) (t : Bool) : indicator (ports.target t w) = !indicator w := by
  have h : port (StillGround.flip (port w.1) w.1) = port w.1 := ports.stable w.1
  simp [indicator,Port.target,ports,h,StillGround.flip]

theorem factor (r : Bool) (w : Point (2*m)) :
    ports.O (record x y f r) w =
      ports.O f w * if indicator w = r then (y:ℂ) else x := by
  simp only [Port.O,record,toggles]
  cases indicator w <;> cases r <;> simp <;> ring

theorem score_record : score (record x y f) = 2*x*y*signal f := by
  rw [score_sum,Fintype.sum_bool]
  simp only [signal,Law.inner,Complex.re_sum,← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [factor,factor]
  cases h : indicator w <;> simp [record,h,Complex.mul_re,Complex.mul_im] <;> ring

theorem both :
    score (record x y f) = 2*x*y*signal f ∧
    score (otherBasis (record x y f)) = 2*x*y*signal (f ∘ C) := by
  have e : otherBasis (record x y f) = record x y (f ∘ C) := rfl
  rw [e]
  exact ⟨score_record _ _ _,score_record _ _ _⟩

end ClockNetwork.Resident.Ring.Side
