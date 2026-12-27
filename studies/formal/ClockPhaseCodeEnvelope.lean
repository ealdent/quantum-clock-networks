import Formal.ClockPhaseCodeDefect

/-!
Control the total real reproducing kernel, including its constant
term. This bound gives uniform positive slack for the remainder.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PhaseCode
open Readout Resonance Register Offset Apparatus Grouped

open Spectrum Arithmetic Storage Density
open scoped ComplexConjugate
variable {a ε z : ℝ} {r : Fin 28 → ℝ}
open Onset Onset.Past FiniteDial

def response (a : ℝ) (r : Fin 28 → ℝ) (s : ℝ) :=
  ∑ k, (Past.kernel (beats a) (r k) s).re

theorem envelope (h : Near a ε r) (u : 0 < ε) (s : ℝ) :
    response a r s ≤ 28 + 745*(56*ε) := by
  let o : ↥(beats a) := ⟨0,mem_insert_self ..⟩
  have m (x : ↥(beats a)) :
      (∑ k, (rotation x.val (r k) * conj (rotation x.val s)).re) ≤
        (if x=o then (28:ℝ) else 0) + 56*ε := by
    rw [← Complex.re_sum,← sum_mul]
    by_cases q : x=o
    · subst x
      have z : 0 ≤ 56*ε := by positivity
      simpa [o,rotation] using z
    rw [if_neg q,zero_add]
    have v : x.val ≠ 0 := fun g => q (Subtype.ext g)
    apply (Complex.re_le_norm _).trans
    rw [norm_mul,RCLike.norm_conj,mod_one,mul_one]
    exact PhaseCode.error h x.property v
  simp only [response,Past.kernel,Complex.re_sum]
  rw [sum_comm]
  apply (sum_le_sum (fun i _ => m i)).trans
  rw [sum_add_distrib,sum_ite_eq',if_pos (mem_univ _),sum_const,card_univ,
    Fintype.card_coe,nsmul_eq_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast clock_count a)
    (by positivity))

theorem budget {p : ℝ} (v : 0 < p) (d : p < 1/28) :
    ∃ ε : ℝ, 0 < ε ∧ p * (28 + 745*(56*ε)) < 1 := by
  let ε := (1-28*p)/(2*745*56*p)
  have u : 0 < 1-28*p := by linarith
  refine ⟨ε,by unfold ε; positivity,?_⟩
  have m : p * (28 + 745*(56*ε)) = (1+28*p)/2 := by
    unfold ε
    field_simp
    ring
  linarith

end ClockNetwork.PhaseCode
