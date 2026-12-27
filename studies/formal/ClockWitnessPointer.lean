import Formal.ClockWitnessWidth

/-!
An explicit d-state memory. Its Fourier components lie on
orthogonal axes. A single conjugate Fourier meter reads the
tags optimally for all nonnegative choices of amplitudes.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Witness
open Readout Resonance Register

variable {d : ℕ} [NeZero d]

open scoped ComplexConjugate
def pointer (d : ℕ) [NeZero d] : Family (ZMod d) (ZMod d) where
  vec t := four (-t)
  orth i j := by simp only [four_orth,neg_inj]

theorem pointer_complete (u : ZMod d → ℂ) :
    (pointer d).coefficients u = expand (tone d).vec u := by
  funext i
  refine sum_congr rfl fun j _ => ?_
  change conj (four (-i) j) * u j = u j * four j i
  rw [four_neg,starRingEnd_self_apply,four_flip,mul_comm]

theorem pointer_prob (t : ZMod d) (u : ZMod d → ℂ) :
    (pointer d).detector.effect t u u = (↑(Complex.normSq (dot (four (-t)) u)):ℂ) := by
  change (pointer d).element t u u = _
  rw [Family.element,pointer_complete,Family.coordinates,sub_self,zero_div,add_zero,
    ← dual _ u,← Complex.normSq_eq_conj_mul_self]
  rfl

variable (r : ZMod d → ℝ)
def axes (q y : ZMod d) := if q = y then (r q:ℂ) else 0
def written := recover (axes r)

theorem written_tag (t q : ZMod d) : written r t q = four (-t) q * r q := by
  simp [written,recover,expand,axes]

theorem written_mass (q : ZMod d) : weight (change (written r) q) = r q ^ 2 := by
  rw [written,forward,weight,sum_eq_single q]
  · rw [axes,if_pos rfl,Complex.normSq_ofReal,sq]
  · exact fun i _ e => by simp [axes,Ne.symm e]
  simp

theorem written_total : mass (written r) = ∑ q, r q ^ 2 := by
  rw [← fourier_mass,mass]
  exact sum_congr rfl fun i _ => written_mass r i

theorem written_cost : penalty (written r) = ∑ q, cost q * r q ^ 2 := by
  simp only [penalty,written_mass]

theorem per_tick (t : ZMod d) :
    dot (four (-t)) (written r t) = ↑((∑ i, r i) / (d:ℝ)) := by
  rw [dot,sum_div,Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [written_tag,← mul_assoc,← Complex.normSq_eq_conj_mul_self,four_unit,
    ← Complex.ofReal_mul,one_div,inv_mul_eq_div]

theorem written_score :
    score (pointer d).detector (written r) = (∑ i, r i)^2 / (d:ℝ) := by
  simp only [score,pointer_prob,per_tick,Complex.ofReal_re,Complex.normSq_ofReal,
    sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  have h : (d:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  field_simp

end ClockNetwork.Witness
