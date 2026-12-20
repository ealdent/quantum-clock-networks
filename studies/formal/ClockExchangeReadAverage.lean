import Formal.ClockExchangeReadRephase

/-!
Average the ordinary binary trace over any finite family
of phases. Keep unnormalized sums until the last step.
The coefficient multiplying an entry depends only on the
phase family and the two basis positions.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ExchangeRead
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection Witness Real
open scoped ComplexConjugate Kronecker
variable {X Y Z J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
variable {H F : Z → ℝ} {t s : ℝ} {f : Bool} {ρ σ : Mat Z}
variable {i j : Z} {M : Operator (Z × Z)}

def multiplier (g : J → Z → ℂ) (x y : Z) := ∑ k, g k x * conj (g k y)

variable {g : J → Z → ℂ}

omit [Fintype Z] in
theorem same (h : ∀ k, UnitPhases (g k)) (x y : Z) (a : ∀ k, g k x = g k y) :
    multiplier g x y = (Fintype.card J:ℂ) := by
  unfold multiplier
  simp [a,fun k => unit_cancel (h k) y]

omit [Fintype Z] in
theorem cancel (e : Equiv.Perm J) (x y : Z) {c : ℂ} (p : c ≠ 1)
    (q : ∀ k, g (e k) x * conj (g (e k) y) = c * (g k x * conj (g k y))) :
    multiplier g x y = 0 := by
  have u := Equiv.sum_comp e fun k => g k x * conj (g k y)
  simp only [q,← mul_sum] at u
  by_contra h
  exact p (mul_right_cancel₀ h (u.trans (one_mul _).symm))

def component (M : Operator Z) (x y : Z) := LinearMap.toMatrix' M x y

theorem bound {M : Operator Z} (a : Effect M) (b : i ≠ j) :
    2 * ‖component M i j‖ ≤ 1 := by
  have e : ∀ v : Z → ℂ, dot (Meter.ket i) v = v i := by
    intro v
    simp [dot,Meter.ket]
  have u : dot (Meter.ket i) (Meter.ket j) = 0 := by
    rw [e];simp [Meter.ket,b.symm]
  have v := EnergyShell.off_diagonal a u
  rw [Quadrature.dirac,Quadrature.dirac,e] at v
  have d : (fun z => if z = j then (1:ℂ) else 0) = Meter.ket j := by
    funext z
    simp [Meter.ket,eq_comm]
  rw [component,LinearMap.toMatrix'_apply,d]
  nlinarith only [v]

theorem average (M : Operator Z) (v : Mat Z) (g : J → Z → ℂ) :
    ∑ k, BinaryStates.probability M (rotate (g k) v) =
      ∑ x, ∑ y, (component M x y * (multiplier g y x * v y x)).re := by
  simp only [component,BinaryStates.probability,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,
    Complex.re_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← Complex.re_sum,multiplier,sum_mul,mul_sum]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [rotate,mul_right_comm (g k y)]

theorem average_diff (M : Operator Z) (v w : Mat Z) (g : J → Z → ℂ) :
    ∑ k, (BinaryStates.probability M (rotate (g k) v) -
          BinaryStates.probability M (rotate (g k) w)) =
      ∑ x, ∑ y, (component M x y * (multiplier g y x * (v y x - w y x))).re := by
  simp only [mul_sub,Complex.sub_re,sum_sub_distrib,average]

end ClockNetwork.ExchangeRead
