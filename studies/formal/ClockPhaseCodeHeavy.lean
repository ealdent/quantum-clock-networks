import Formal.ClockPhaseCodeCombine

/-!
Assign exactly the same positive probability p to 28 distinct
outcomes, one at the target and 27 before any chosen cutoff.
The auxiliary outcomes carry the remaining probability.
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

theorem rest {A : Type} [Fintype A] (R : Rule levels a A) {l : Fin 28 → A}
    (i : Function.Injective l) (d : ∀ k, R.prob (l k) = p) :
    (∑ j ∈ univ \ univ.image l, R.prob j) = 1 - 28*p := by
  rw [sum_sdiff_eq_sub (subset_univ _),R.total,sum_image i.injOn]
  simp only [d,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num

theorem heavy (h : a ≠ 0) (v : 0 < p) (q : p < 1/28) (o : z ≤ t) :
    ∃ (A : Type) (_ : Fintype A) (R : Rule levels a A) (l : Fin 28 → A),
      Fintype.card A ≤ 773 ∧ Function.Injective R.time ∧ Function.Injective l ∧
      R.time (l 0) = t ∧ (∀ k, R.prob (l k) = p) ∧
      (∀ i, i ≠ l 0 → R.time i < z) ∧
      (∑ i ∈ univ \ univ.image l, R.prob i) = 1 - 28*p := by
  obtain ⟨δ,u,d⟩ := budget v q
  obtain ⟨r,g,e,m,w⟩ := visits h u (sub_nonpos.mpr o)
  obtain ⟨Y,f,P,b⟩ := patch h v q d u w
  let l : Fin 28 → (Fin 28 ⊕ Y) := Sum.inl
  let R := (P.rule v).translated t
  have i : Function.Injective l := Sum.inl_injective
  refine ⟨_,_,R,l,?_,fun _ _ r => P.injective e (add_right_cancel r),i,?_,
    fun _ => rfl,?_,?_⟩
  · rw [Fintype.card_sum,Fintype.card_fin]
    omega
  · change r 0 + t = t
    rw [g,zero_add]
  · intro j k
    exact lt_sub_iff_add_lt.mp (P.earlier m j k)
  exact rest R i (fun _ => rfl)

end ClockNetwork.PhaseCode
