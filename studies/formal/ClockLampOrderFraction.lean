import Formal.ClockLampOrderSchedule

/-!
Each retained conditional probability moves by at most ε.
The corrective mass can have any outcome distribution. The
bound counts this whole mass, with no conditioning on retention.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampOrder
open Readout Resonance Register Offset Apparatus Grouped

open LampLimit LampFrame PhaseCode FiniteDial Spectrum Arithmetic Storage Density
open scoped ComplexConjugate
open Onset Past LampOrbit
variable {A Y : Type} [Fintype A] [Fintype Y] {a ε : ℝ}
variable {D : Rule levels a (A ⊕ Y)} {p : Pattern A (Fin 28)}

theorem rest (q : Copy p ε D) : ∑ i : Y, D.prob (.inr i) = 1-LampOrbit.share ε := by
  have h := D.total
  rw [Fintype.sum_sum_type] at h
  simp only [q.mass,← mul_sum,p.total,mul_one] at h
  linarith

def tolerance (ε : ℝ) := LampOrbit.share ε * ε + (1 - LampOrbit.share ε)

theorem small (e : 0 < ε) : tolerance ε ≤ 1492 * ε := by
  unfold tolerance LampOrbit.share
  field_simp
  nlinarith

theorem compare (q : Copy p ε D) (e : 0 < ε) (x : A → ℝ) (y : A ⊕ Y → ℝ)
    (h : ∀ k, x k ∈ Set.Icc (0:ℝ) 1) (g : ∀ i, y i ∈ Set.Icc (0:ℝ) 1)
    (m : ∀ i, |y (.inl i) - x i| ≤ ε) :
    |(∑ i, D.prob i*y i) - ∑ i, p.prob i*x i| ≤ tolerance ε := by
  let s := LampOrbit.share ε
  have f : 0 ≤ 1-s := by rw [← rest q]; exact sum_nonneg fun i _ => (D.positive _).le
  have t : 0 < s := share_pos e
  have r : (∑ i : Y, D.prob (.inr i)*y (.inr i)) ∈ Set.Icc (0:ℝ) (1-s) := by
    constructor
    · exact sum_nonneg fun i _ => mul_nonneg (D.positive _).le (g _).1
    rw [← rest q]
    exact sum_le_sum fun i _ => mul_le_of_le_one_right (D.positive _).le (g _).2
  have l (i : A) : s*(-ε)-(1-s) ≤ s*y (.inl i)-x i ∧ s*y (.inl i)-x i ≤ s*ε := by
    have b := abs_le.mp (m i)
    constructor
    · linarith only [mul_le_mul_of_nonneg_left b.1 t.le,mul_le_mul_of_nonneg_left (h i).2 f]
    linarith only [mul_le_mul_of_nonneg_left b.2 t.le,mul_nonneg f (h i).1]
  have w (c : ℝ) : ∑ i, p.prob i*c = c := by rw [← sum_mul,p.total,one_mul]
  have a := sum_le_sum (s:=univ) fun i _ =>
    mul_le_mul_of_nonneg_left (l i).1 (p.positive i).le
  have b := sum_le_sum (s:=univ) fun i _ =>
    mul_le_mul_of_nonneg_left (l i).2 (p.positive i).le
  rw [w] at a
  rw [w (s*ε)] at b
  rw [Fintype.sum_sum_type]
  have z (i : A) : D.prob (.inl i)*y (.inl i) =
      p.prob i*(s*y (.inl i)-x i) + p.prob i*x i := by rw [q.mass]; unfold s; ring
  simp only [z,sum_add_distrib]
  change |_ + _ + _ - _| ≤ s*ε+(1-s)
  exact abs_le.mpr ⟨by linarith only [a,r.1],by linarith only [b,r.2]⟩

end ClockNetwork.LampOrder
