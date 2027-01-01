import ClockFlow.LowTail
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Bounds on the angle between a vector and its filtered version
from the first three heat moments and the initial mean energy. -/
noncomputable section
namespace ClockFlow.Rare
open Real
variable {p q E s t v b r x y z u k m c H Z D : ℝ}

open MeasureTheory
variable {f : ℝ}

structure Tilt (q b r f : ℝ) : Prop where
  nonneg : 0 ≤ q
  jensen : eps q ≤ b
  sq : b^2 ≤ r
  unit : r ≤ b
  coarse : eps q ≤ b-r+(q+1)*eps q*b
  third : eps q ≤ b-r-f+2*(q+1)*eps q*b
  sharp : (q+1)*eps q ≤ 1/16 → eps q*(1-slope q*eps q) ≤ b-slope q*r

theorem basic (a : 0 ≤ s) (h : 0 ≤ q) :
    eps q*(1+q-s) ≤ eps s - eps s^2+(q+1)*eps q*eps s ∧
    eps q*(1+q-s) ≤ eps s - 2*eps s^2+eps s^3+2*(q+1)*eps q*eps s := by
  have k := eps_pos s
  have l := eps_pos q
  have m := sub_nonneg.mpr (small a)
  constructor
  · linarith only [mul_le_mul_of_nonneg_right (touch s q) m, mul_nonneg (mul_nonneg k.le l.le) a]
  have t := mul_le_mul_of_nonneg_right (touch s q) (sq_nonneg (1-eps s))
  have g := mul_nonneg (mul_nonneg l.le a) (mul_nonneg k.le (show 0 ≤ 2-eps s by linarith))
  linarith only [t,g,mul_nonneg (mul_nonneg l.le (sq_nonneg (eps s))) (show 0 ≤ 1+q by linarith)]

def test (l j u v w q b r f : ℝ) := l+j*q+u*b+v*r+w*f

theorem tilt (rule : ∀ l j u v w,
    (∀ s, 0 ≤ s → 0 ≤ test l j u v w s (eps s) (eps s^2) (eps s^2-eps s^3)) →
    0 ≤ test l j u v w q b r f) : Tilt q b r f := by
  unfold test at rule
  have a : 0 ≤ q := by simpa using rule 0 1 0 0 0 (by intro s h; simpa)
  refine ⟨a,?_,?_,?_,?_,?_,?_⟩
  · have d := rule (-(1+q)*eps q) (eps q) 1 0 0 (fun s _ => by linarith only [touch s q])
    linarith
  · have d := rule (b^2) 0 (-2*b) 1 0 (fun s _ => by nlinarith [sq_nonneg (b-eps s)])
    linarith
  · have d := rule 0 0 1 (-1) 0 (fun s h => by nlinarith [eps_pos s,small h])
    linarith
  · have d := rule (-(1+q)*eps q) (eps q) (1+(q+1)*eps q) (-1) 0
      (fun _ h => by linarith only [(basic h a).1])
    linarith
  · have d := rule (-(1+q)*eps q) (eps q) (1+2*(q+1)*eps q) (-1) (-1)
      (fun _ h => by linarith only [(basic h a).2])
    linarith
  intro p
  have d := rule (-(eps q*(1-slope q*eps q))-eps q*(1-2*slope q*eps q)*q)
    (eps q*(1-2*slope q*eps q)) 1 (-slope q) 0
    (fun _ h => by linarith only [tangent h a p])
  linarith only [d]

theorem spectral (μ : Measure ℝ) [IsProbabilityMeasure μ] (pos : ∀ᵐ s ∂μ, 0 ≤ s)
    (hi : Integrable (fun s => s) μ) :
    Tilt (∫ s, s ∂μ) (∫ s, eps s ∂μ) (∫ s, eps s^2 ∂μ) (∫ s, eps s^2-eps s^3 ∂μ) := by
  have hp (n : ℕ) : Integrable (fun s => eps s^n) μ := by
    apply (integrable_const (μ := μ) (1:ℝ)).mono'
    · have a : Continuous (fun s => eps s^n) := by unfold eps; fun_prop
      exact a.aestronglyMeasurable
    filter_upwards [pos] with s h
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (eps_pos _).le _)]
    exact pow_le_one₀ (eps_pos _).le (small h)
  have he : Integrable eps μ := by simpa using hp 1
  apply tilt
  intro l j u v w m
  have t := integral_nonneg_of_ae (μ := μ) (pos.mono m)
  unfold test at t ⊢
  have hf := (hp 2).sub (hp 3)
  erw [integral_add ((((integrable_const l).add (hi.const_mul j)).add (he.const_mul u)).add
    ((hp 2).const_mul v)) (hf.const_mul w),
    integral_add (((integrable_const l).add (hi.const_mul j)).add (he.const_mul u))
      ((hp 2).const_mul v),
    integral_add ((integrable_const l).add (hi.const_mul j)) (he.const_mul u),
    integral_add (integrable_const l) (hi.const_mul j)] at t
  erw [integral_const_mul j (fun s : ℝ => s)] at t
  simpa [Measure.real,integral_const_mul] using t

end ClockFlow.Rare
