import Formal.ClockWitnessGuess

/-!
Cauchy for arbitrary positive measurement effects with different
weights on the Fourier components. The weights will track either
energy width or the number of repeated energy differences.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Witness
open Readout Resonance Register

variable {Y : Type} [Fintype Y] {d : ℕ} [NeZero d]

open scoped ComplexConjugate
variable (Q : Meter d Y) (t : ZMod d) (u v : Y → ℂ)

theorem bilinear (a b : ℂ) :
    Q.effect t (a • u) (b • v) = conj a * b * Q.effect t u v := by
  change Q.effect t (fun y => a*u y) (fun y => b*v y) = _
  rw [Q.scaled,← Q.adjoint,Q.scaled,map_mul,Q.adjoint]
  ring

theorem real_bilinear (a b : ℝ) :
    (Q.effect t ((a:ℂ) • u) ((b:ℂ) • v)).re = a*b*(Q.effect t u v).re := by
  rw [bilinear,Complex.conj_ofReal,← Complex.ofReal_mul,Complex.re_ofReal_mul]

theorem split_weight {a b : ℝ} (p : 0 < a) (q : 0 < b) :
    2*(Q.effect t u v).re ≤ b⁻¹*(a*(Q.effect t u u).re) + a⁻¹*(b*(Q.effect t v v).re) := by
  have k := cross_bound Q t ((a:ℂ) • u) ((b:ℂ) • v)
  rw [real_bilinear,real_bilinear,real_bilinear] at k
  field_simp
  linarith only [k]

variable {K : Type} [Fintype K] (b : K → ℝ) (p : ∀ i, 0 < b i)
include p
theorem weighted (f : K → Y → ℂ) :
    (Q.effect t (fun y => ∑ i, f i y) (fun y => ∑ i, f i y)).re ≤
      (∑ i, (b i)⁻¹) * ∑ i, b i * (Q.effect t (f i) (f i)).re := by
  have k := sum_le_sum (s:=univ) fun i _ =>
    sum_le_sum (s:=univ) fun j _ => split_weight Q t (f i) (f j) (p i) (p j)
  have h := effect_sum Q t f (fun _ => 1) (fun _ => 1)
  unfold expand at h
  simp only [map_one,one_mul] at h
  rw [h]
  simp only [Complex.re_sum]
  simp only [sum_add_distrib,← sum_mul,← mul_sum] at k
  linarith only [k]

end ClockNetwork.Witness
