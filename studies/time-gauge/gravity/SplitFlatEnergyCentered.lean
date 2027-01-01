import SplitFlatEnergy

/-! # Exact factorization for disjoint supports, also with scalar terms -/
noncomputable section
namespace ADM.Split.FlatPair
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat
open Cost
open scoped BigOperators Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 950000
set_option maxRecDepth 3000

variable {n : ℕ}

open scoped ComplexConjugate
variable {r : ℕ} {b : ℝ} {x y : Cell n} {P Q : Chart n Slot}

private theorem factor_word (l m : List (Addr n Slot))
    (h : ∀ a ∈ l, ∀ b ∈ m, a.1 ≠ b.1) :
    Grid.gram ((Fock n).W l 1) ((Fock n).W m 1) =
      conj (vacuum ((Fock n).W l)) * vacuum ((Fock n).W m) := by
  cases l with
  | nil =>
    rw [Family.W_nil, vact, Module.End.one_apply, Grid.gram_unit (1 : Repeat.State),
      MvPolynomial.coeff_zero_one,
      map_one (starRingEnd ℂ), one_mul]
    rfl
  | cons a l =>
    rw [word_gram_separate _ _ (List.cons_ne_nil _ _) h, vact, Fock, W.system,
      Wave.Frame.vacuum, map_zero, zero_mul]

/-- Without centering, only the constant terms survive beyond the overlap radius. -/
theorem block_factor_far (he : y ∉ Cost.ball (r+r) x)
    (hp : P.On (fun l => ∀ a ∈ l, Within r x a.1))
    (hq : Q.On (fun l => ∀ a ∈ l, Within r y a.1)) :
    Grid.gram (P.wick (Fock n) 1) (Q.wick (Fock n) 1) =
      conj (vacuum (P.wick (Fock n))) * vacuum (Q.wick (Fock n)) := by
  rw [← Finite.realizes.inner]
  simp only [Block.wick, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    smul_eq_mul, sum_inner, Finset.sum_mul]
  simp only [inner_sum, inner_smul_left, inner_smul_right, Finite.realizes.inner, map_mul,
    Complex.conj_ofReal, Finset.mul_sum]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  by_cases hu : P.c i = 0
  · simp [hu]
  by_cases hv : Q.c j = 0
  · simp [hv]
  have h : ∀ a ∈ P.w i, ∀ b ∈ Q.w j, a.1 ≠ b.1 := by
    intro a ha b hb e
    have h := hp i hi hu a ha
    rw [e] at h
    exact he (Cost.mem_ball.mpr (h.add (hq j hj hv b hb).symm))
  rw [factor_word _ _ h]
  ring

theorem block_sum_centered (P : Cell n → Chart n Slot)
    (hb : ∀ x, ‖Finite.embed ((P x).wick (Fock n) 1)‖ ≤ b)
    (hp : ∀ x, vacuum ((P x).wick (Fock n)) = 0)
    (hs : ∀ x, (P x).On (fun l => ∀ a ∈ l, Cost.Within r x a.1)) :
    ‖Finite.embed (∑ x, (P x).wick (Fock n) 1)‖ ≤
      Real.sqrt ((↑((4*r+1)^3 : ℕ)) : ℝ) * Real.sqrt (count n) * b := by
  refine sparse_sum_norm _ (Cost.ball (r+r)) (fun x => ?_) (fun x y he => ?_) hb
  · exact (Cost.card_ball _ _).trans_eq (by rw [show 2*(r+r)+1 = 4*r+1 by omega])
  · rw [block_factor_far he (hs x) (hs y), hp y, mul_zero]

#print axioms block_factor_far
#print axioms block_sum_centered

end ADM.Split.FlatPair
