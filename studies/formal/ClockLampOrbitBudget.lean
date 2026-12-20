import Formal.ClockLampOrbitDefect

/-!
The reproducing kernel is real after taking its real part.
For positive phase tolerance ε, retaining a share 1/(1+1491 ε)
of the nearly complete pattern leaves strict positive slack.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampOrbit
open Readout Resonance Register Offset Apparatus Grouped

open LampLimit LampFrame PhaseCode FiniteDial Spectrum Arithmetic Storage Density
open scoped ComplexConjugate
open Onset Past
variable {A B : Type} [Fintype A] [Fintype B] {a ε z : ℝ} {p : Pattern A (Fin 28)} {r : A → ℝ}
variable (c : p.Complete) (d : Close p a ε r)
include c d

def response (p : Pattern A (Fin 28)) (a : ℝ) (r : A → ℝ) (s : ℝ) :=
  ∑ k, p.prob k * (Past.kernel (beats a) (r k) s).re

theorem envelope (e : 0 < ε) (s : ℝ) :
    LampOrbit.response p a r s ≤ 1+1490*ε := by
  let o : ↥(beats a) := ⟨0,mem_insert_self ..⟩
  have m (x : ↥(beats a)) :
      (∑ k, p.prob k * (rotation x.val (r k)*conj (rotation x.val s)).re) ≤
        (if x=o then (1:ℝ) else 0) + 2*ε := by
    by_cases q : x=o
    · subst x
      simpa [o,rotation,p.total] using (show (1:ℝ) ≤ 1+2*ε by linarith)
    rw [if_neg q,zero_add]
    have v : x.val ≠ 0 := fun g => q (Subtype.ext g)
    have t := defect c d x.property v
    have y : (p.toDraw.avg (fun k => rotation x.val (r k))*conj (rotation x.val s)).re ≤ 2*ε := by
      apply (Complex.re_le_norm _).trans
      rwa [norm_mul,RCLike.norm_conj,mod_one,mul_one]
    simpa only [Draw.avg,sum_mul,Complex.re_sum,mul_assoc,Complex.re_ofReal_mul] using y
  simp only [LampOrbit.response,Past.kernel,Complex.re_sum,mul_sum]
  rw [sum_comm]
  apply (sum_le_sum (fun i _ => m i)).trans
  rw [sum_add_distrib,sum_ite_eq',if_pos (mem_univ _),sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
  have b := mul_le_mul_of_nonneg_right (by exact_mod_cast clock_count a :
    ((beats a).card:ℝ) ≤ 745) e.le
  linarith

end ClockNetwork.LampOrbit
