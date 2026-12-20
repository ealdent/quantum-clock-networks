import Formal.ClockPhaseCodeEntropy

/-!
Bound small probabilities by a tangent to −x log x at a
positive reference mass. The total correction cost tends to
zero without requiring a fixed number of positive outcomes.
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
variable {p t : ℝ}

theorem tangent {x y : ℝ} (h : 0 < x) (v : 0 < y) :
    -x * Real.log x ≤ -x * Real.log y + y - x := by
  have e := Real.log_le_sub_one_of_pos (show 0 < y/x by positivity)
  rw [Real.log_div v.ne' h.ne'] at e
  have g := mul_le_mul_of_nonneg_left e h.le
  rw [mul_sub x (y/x),mul_div_cancel₀ _ h.ne'] at g
  linarith

variable {A : Type} [Fintype A] (R : Rule levels a A)

theorem batch (S : Finset A) {y : ℝ} (v : 0 < y) :
    ∑ i ∈ S, -R.prob i * Real.log (R.prob i) ≤
      -(∑ i ∈ S, R.prob i) * Real.log y + S.card*y - (∑ i ∈ S, R.prob i) := by
  apply (sum_le_sum (fun i (_ : i ∈ S) => tangent (R.positive i) v)).trans_eq
  rw [sum_sub_distrib,sum_add_distrib,← sum_mul,sum_neg_distrib,sum_const,nsmul_eq_mul]

theorem overhead (n : Fintype.card A ≤ 773) {l : Fin 28 → A} (i : Function.Injective l)
    (d : ∀ k, R.prob (l k) = p) {y : ℝ} (v : 0 < y) :
    entropy R ≤ Real.log 28 + 773*y + (1-28*p) * (-Real.log y) := by
  let L := univ.image l
  have c : L.card = 28 := by
    unfold L
    rw [card_image_of_injective _ i,card_univ,Fintype.card_fin]
  have e := rest R i d
  have f : ∑ j ∈ L, R.prob j = 28*p := by
    unfold L
    rw [sum_image i.injOn]
    simp only [d,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num
  have m : ((univ \ L).card:ℝ) * y ≤ 773*y := mul_le_mul_of_nonneg_right
    (by exact_mod_cast (card_le_univ (univ \ L)).trans n) v.le
  have g := batch R (univ \ L) v
  have b := batch R L (by norm_num : (0:ℝ)<1/28)
  change (∑ j ∈ univ \ L, R.prob j) = _ at e
  rw [e] at g
  rw [f,c,one_div,Real.log_inv] at b
  push_cast at b
  have a' : 28*p ≤ 1 := by linarith [d 0,PhaseCode.upper R (l 0)]
  unfold entropy
  rw [← sum_sdiff (subset_univ L)]
  have t := mul_le_mul_of_nonneg_right a' (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 28))
  linarith only [g,b,m,t]

end ClockNetwork.PhaseCode
