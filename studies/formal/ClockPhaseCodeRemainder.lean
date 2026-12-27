import Formal.ClockPhaseCodeEnvelope

/-!
Use one real correction at every auxiliary label. Its total is
one minus the mass of the 28 desired labels and its moments are
the exact negatives of their phase errors.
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
variable {A : Type} [Fintype A] (R : Rule (fun i : ↥(beats a) => i.val) 1 A)
variable {p : ℝ}

def extra (p : ℝ) (r : Fin 28 → ℝ) (i : A) :=
  R.prob i * (1 - p * response a r (R.time i))

theorem surplus (v : 0 < p) (d : p * (28 + 745*(56*ε)) < 1)
    (u : 0 < ε) (h : Near a ε r) (i : A) : 0 < extra R p r i :=
  mul_pos (R.positive i) (sub_pos.mpr
    ((mul_le_mul_of_nonneg_left (envelope h u _) v.le).trans_lt d))

theorem reproduce_sum {x : ℝ} (b : x ∈ beats a) (c : -x ∈ beats a) (r : Fin 28 → ℝ) :
    ∑ i, (R.prob i:ℂ) * (response a r (R.time i):ℂ) * rotation x (R.time i) =
      ∑ k, rotation x (r k) := by
  simp only [response,Complex.ofReal_sum,mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => real_reproduce R b c (r k)

theorem total (p : ℝ) (r : Fin 28 → ℝ) :
    ∑ i, extra R p r i = 1 - 28*p := by
  have o : 0 ∈ beats a := mem_insert_self ..
  have e := reproduce_sum R o (by rwa [neg_zero]) r
  simp only [rotation,zero_mul,Complex.ofReal_zero,Complex.exp_zero,mul_one,
    ← Complex.ofReal_mul,← Complex.ofReal_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at e
  have j : ∑ i, R.prob i * response a r (R.time i) = 28 := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_ofNat,Nat.cast_ofNat,mul_one] using e
  simp only [extra,mul_sub,mul_one,mul_left_comm (R.prob _) p,sum_sub_distrib,R.total,← mul_sum,j]
  ring

theorem balance (p : ℝ) (r : Fin 28 → ℝ) {x : ℝ} (b : x ∈ beats a)
    (c : -x ∈ beats a) (q : x ≠ 0) :
    ∑ i, (extra R p r i:ℂ) * rotation x (R.time i) =
      -(p:ℂ) * ∑ k, rotation x (r k) := by
  have e := R.zero ⟨x,b⟩ ⟨0,mem_insert_self ..⟩ (fun l => q (congrArg Subtype.val l))
  simp only [sub_zero,one_mul] at e
  have m (i : A) : (extra R p r i:ℂ) * rotation x (R.time i) =
      (R.prob i:ℂ) * rotation x (R.time i) -
      p * ((R.prob i:ℂ) * (response a r (R.time i):ℂ) * rotation x (R.time i)) := by
    unfold extra
    push_cast
    ring
  simp only [m,sum_sub_distrib,e,← mul_sum,reproduce_sum R b c,zero_sub,neg_mul]

end ClockNetwork.PhaseCode
