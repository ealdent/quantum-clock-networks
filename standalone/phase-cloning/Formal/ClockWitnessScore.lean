import Formal.ClockWitnessWeights

/-!
A single family of weighted upper bounds holds simultaneously
for every memory detector. Only the masses in each Fourier
residue enter the right side.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Witness
open Readout Resonance Register

variable {Y : Type} [Fintype Y] {d : ℕ} [NeZero d]

open scoped ComplexConjugate
variable (Q : Meter d Y) (w : Tags d Y) (b : ZMod d → ℝ) (p : ∀ q, 0 < b q)
def weightedMass (b : ZMod d → ℝ) (v : Tags d Y) := ∑ q, b q * weight (v q)
def inverseMean (b : ZMod d → ℝ) := (∑ q, (b q)⁻¹) / (d:ℝ)

theorem scale_effect (t : ZMod d) (u : Y → ℂ) (a : ℂ) :
    (Q.effect t (a • u) (a • u)).re = Complex.normSq a * (Q.effect t u u).re := by
  rw [bilinear,← Complex.normSq_eq_conj_mul_self,Complex.re_ofReal_mul]

include p
theorem one_guess (t : ZMod d) :
    (Q.effect t (w t) (w t)).re ≤
      inverseMean b * ∑ q, b q * (Q.effect t (change w q) (change w q)).re := by
  let v q := four (-t) q • change w q
  have h : (fun y => ∑ q, v q y) = w t := congrFun (rewind w) t
  have k := weighted Q t b p v
  rw [h] at k
  refine k.trans_eq ?_
  have eq (q : ZMod d) : b q * (Q.effect t (v q) (v q)).re =
      (b q * (Q.effect t (change w q) (change w q)).re) / d := by
    unfold v;rw [scale_effect,four_unit];ring
  simp only [eq,← sum_div,inverseMean]
  ring

theorem score_bound :
    score Q w ≤ inverseMean b * weightedMass b (change w) := by
  have a := sum_le_sum (s:=univ) fun i _ => one_guess Q w b p i
  rw [← mul_sum,sum_comm (f:=fun i q => b q * (Q.effect i (change w q) (change w q)).re)] at a
  simp only [← mul_sum,← Complex.re_sum,Q.total,dot_self,Complex.ofReal_re] at a
  rw [Complex.re_sum] at a
  exact a

end ClockNetwork.Witness
