import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.Basic

/- **Before and after without a time.** One unchanging state contains several moments. There are registers, and at each moment some of them hold a record. A record that is there at one moment is also there at all later ones. This page shows that then the order of the moments, with its direction, can be read off from the one unchanging state. One only has to ask which records come with which. No clock is read, and no direction is put in: the direction is the one in which the records become more. -/
namespace Blank
open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {n : ℕ}

/-- The unchanging state is the sum of the moments `x k`. The question `R i` asks whether the record `i` is there. At the moment `k` exactly the records up to `k` are there. -/
structure Written (Ψ : V) (x : Fin n → V) (R : Fin n → V →L[ℂ] V) : Prop where
  sum : Ψ = ∑ k, x k
  differ : ∀ k l, k ≠ l → ⟪x k, x l⟫_ℂ = 0
  there : ∀ i k, i ≤ k → R i (x k) = x k
  blank : ∀ i k, k < i → R i (x k) = 0
  real : ∀ k, x k ≠ 0

variable {Ψ : V} {x : Fin n → V} {R : Fin n → V →L[ℂ] V}

/-- What is left when the record `i` has been found: the moments from `i` on. -/
theorem found (h : Written Ψ x R) (i : Fin n) : R i Ψ = ∑ k ∈ Finset.univ.filter (i ≤ ·), x k := by
  rw [h.sum, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with g
  · exact h.there i k g
  · exact h.blank i k (not_le.mp g)

/-- The chance to find a moment from `i` on. -/
theorem weigh (h : Written Ψ x R) (S : Finset (Fin n)) : ‖∑ k ∈ S, x k‖ ^ 2 = ∑ k ∈ S, ‖x k‖ ^ 2 := by
  classical
  have e : ⟪∑ k ∈ S, x k, ∑ k ∈ S, x k⟫_ℂ = ((∑ k ∈ S, ‖x k‖ ^ 2 : ℝ) : ℂ) := by
    rw [sum_inner, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [inner_sum, Finset.sum_eq_single k (fun l _ hl => h.differ k l hl.symm) (fun g => absurd hk g), inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  have c : ⟪∑ k ∈ S, x k, ∑ k ∈ S, x k⟫_ℂ = ((‖∑ k ∈ S, x k‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  exact Complex.ofReal_inj.mp (c.symm.trans e)

/-- **Earlier and later, read from one unchanging state.** Whenever the record `j` is found, the record `i` is found as well. This is true exactly if the moment `i` is not later than the moment `j`. -/
theorem before (h : Written Ψ x R) (i j : Fin n) : R i (R j Ψ) = R j Ψ ↔ i ≤ j := by
  classical
  constructor
  · intro e
    by_contra g
    have g' : j < i := not_le.mp g
    have l : R i (R j Ψ) = ∑ k ∈ Finset.univ.filter (i ≤ ·), x k := by
      rw [found h j, map_sum, Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases a : i ≤ k
      · rw [if_pos (g'.le.trans a), if_pos a, h.there i k a]
      · rw [if_neg a]
        split_ifs
        · exact h.blank i k (not_le.mp a)
        · rfl
    have w := weigh h (Finset.univ.filter (j ≤ ·))
    rw [← found h j, ← e, l, weigh h] at w
    have s : ∑ k ∈ Finset.univ.filter (i ≤ ·), ‖x k‖ ^ 2 < ∑ k ∈ Finset.univ.filter (j ≤ ·), ‖x k‖ ^ 2 := by
      refine Finset.sum_lt_sum_of_subset (i := j) (fun k hk => ?_) (by simp) (by simpa using g') (pow_pos (norm_pos_iff.mpr (h.real j)) 2) fun k _ _ => sq_nonneg _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact g'.le.trans hk
    exact absurd w s.ne
  · intro g
    rw [found h j, map_sum]
    refine Finset.sum_congr rfl fun k hk => h.there i k (g.trans (by simpa using hk))

/-- **The direction belongs to the state.** No other order of the moments fits. If a rearrangement `π` of the moments also has the records in order, it is no rearrangement at all. -/
theorem only (h : Written Ψ x R) (π : Equiv.Perm (Fin n)) (other : Written Ψ (fun k => x (π k)) R) : ∀ k, π k = k := by
  have r : ∀ i k, i ≤ π k ↔ i ≤ k := fun i k => by
    constructor
    · intro g
      by_contra c
      have a := other.blank i k (not_le.mp c)
      rw [h.there i (π k) g] at a
      exact h.real _ a
    · intro g
      by_contra c
      have a := other.there i k g
      rw [h.blank i (π k) (not_le.mp c)] at a
      exact h.real _ a.symm
  exact fun k => le_antisymm ((r _ k).mp le_rfl) ((r k k).mpr le_rfl)

#print axioms found
#print axioms weigh
#print axioms before
#print axioms only
end Blank
