import Formal.ClockWitnessScore

/-!
Perfect memory decoding forces orthogonality of the tags.
This holds for arbitrary positive effects, including meters
with more than one internal state for each outcome.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Witness
open Readout Resonance Register

variable {Y : Type} [Fintype Y] {d : ℕ} [NeZero d]

open scoped ComplexConjugate
variable (Q : Meter d Y) (t : ZMod d)

theorem vanishes (u v : Y → ℂ) (h : (Q.effect t u u).re = 0) :
    Q.effect t u v = 0 := by
  by_contra f
  have p : 0 < Complex.normSq (Q.effect t u v) := Complex.normSq_pos.mpr f
  let a := ((Q.effect t v v).re + 1) / Complex.normSq (Q.effect t u v)
  let c := (a:ℂ) * Q.effect t u v
  have x : (Q.effect t (c • u) v).re = (Q.effect t v v).re + 1 := by
    conv_lhs => rw [show v = (1:ℂ) • v from (one_smul ..).symm]
    rw [bilinear,mul_one]
    unfold c
    rw [map_mul,Complex.conj_ofReal,mul_assoc,← Complex.normSq_eq_conj_mul_self,
      ← Complex.ofReal_mul,Complex.ofReal_re]
    exact div_mul_cancel₀ _ p.ne'
  have k := cross_bound Q t (c • u) v
  rw [x,scale_effect,h,mul_zero] at k
  linarith only [k,Q.nonneg t v]

variable (w : Tags d Y)
theorem failure :
    mass w - score Q w =
      ∑ i, ∑ j, if i = j then 0 else (Q.effect i (w j) (w j)).re := by
  rw [sum_comm (f:=fun i j => if i = j then 0 else (Q.effect i (w j) (w j)).re),
    mass,score,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  have k (i : ZMod d) : (if i = j then 0 else (Q.effect i (w j) (w j)).re) =
      (Q.effect i (w j) (w j)).re - (if i = j then (Q.effect i (w j) (w j)).re else 0) := by
    split <;> simp
  simp only [k,sum_sub_distrib,sum_ite_eq',mem_univ,if_true,← Complex.re_sum,Q.total,
    dot_self,Complex.ofReal_re]

theorem misses (h : score Q w = mass w) {i j : ZMod d} (n : i ≠ j) :
    (Q.effect i (w j) (w j)).re = 0 := by
  let a (i j : ZMod d) := if i = j then 0 else (Q.effect i (w j) (w j)).re
  have p (i j) : 0 ≤ a i j := by unfold a; split;exact le_rfl;exact Q.nonneg ..
  have k : ∑ i, ∑ j, a i j = 0 := (failure Q w).symm.trans (sub_eq_zero.mpr h.symm)
  have b := (sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg (fun j _ => p i j))).mp
    k i (mem_univ i)
  have q := (sum_eq_zero_iff_of_nonneg (fun j _ => p i j)).mp b j (mem_univ j)
  simpa [a,n] using q

theorem orthogonal (h : score Q w = mass w) {i j : ZMod d} (n : i ≠ j) :
    dot (w i) (w j) = 0 := by
  rw [← Q.total]
  refine sum_eq_zero fun t _ => ?_
  by_cases k : t = i
  · rw [← Q.adjoint,vanishes Q t _ _ (misses Q w h (k ▸ n)),map_zero]
  exact vanishes Q t _ _ (misses Q w h k)

end ClockNetwork.Witness
