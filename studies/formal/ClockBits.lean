import Formal.ClockTruthTable

/-!
For independent fair program qubits every active site contributes one
independent output bit conditional on the diagram. These are records of
pre-existing alternatives. The probability is over all program values.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Records
open Token Program Reuse Relation

variable {V : Type} {G : SimpleGraph V} [DecidableEq V]

variable [Fintype V]
open Circle

omit [DecidableEq V] in
theorem equal_weight (p r : V → Bool) :
    Complex.normSq (init (fair _) p) = Complex.normSq (init (fair _) r) := by
  simp only [init,map_prod,fair_half]

theorem cylinder (S : Finset V) (r : V → Bool) :
    (∑ p : V → Bool, if ∀ i ∈ S, p i = r i then Complex.normSq (init (fair _) p) else 0) =
      (1/2:ℝ)^S.card := by
  let w (i : V) (b : Bool) : ℝ := if i ∈ S ∧ b ≠ r i then 0 else 1/2
  have point (p : V → Bool) :
      (if ∀ i ∈ S, p i = r i then Complex.normSq (init (fair _) p) else 0) =
        ∏ i, w i (p i) := by
    split
    next e =>
      rw [init,map_prod]
      refine prod_congr rfl fun i _ => ?_
      rw [fair_half]; exact (if_neg (fun h => h.2 (e i h.1))).symm
    next e =>
      push_neg at e
      obtain ⟨i,u,v⟩ := e
      exact (prod_eq_zero (mem_univ i) (by simp [w,u,v])).symm
  have k (i : V) : ∑ b, w i b = if i ∈ S then (1/2:ℝ) else 1 := by
    by_cases a : i ∈ S <;> cases e : r i <;> norm_num [w,a,e]
  simp only [point]
  rw [← Fintype.prod_sum w]
  simp only [k]
  rw [Fintype.prod_ite_mem S (fun _ => (1/2:ℝ)),prod_const]

variable (a : Track G) (z : Pattern G)

theorem independent_bits (S : Finset V) (d : S ⊆ active z.val.2) (r : V → Bool) :
    (∑ p : V → Bool, if ∀ i ∈ S, bit (history a z p) i = r i then
      Complex.normSq (init (fair _) p) else 0) = (1/2:ℝ)^S.card := by
  rw [← cylinder S r,← Equiv.sum_comp (coding a z)
    (fun p => if ∀ i ∈ S, p i = r i then Complex.normSq (init (fair _) p) else 0)]
  refine sum_congr rfl fun p _ => ?_
  have k (i) (e : i ∈ S) : coding a z p i = bit (history a z p) i := if_neg (mem_active.mp (d e))
  rw [equal_weight p (coding a z p)]
  exact if_congr (forall_congr' fun i => forall_congr' fun e => by rw [k i e]) rfl rfl

theorem archive_law (S : Finset V) (d : S ⊆ active z.val.2) (r : V → Bool) :
    (∑ p : V → Bool, if ∀ i ∈ S, saved (history a z p) i = some (r i) then
      Complex.normSq (init (fair _) p) else 0) = (1/2:ℝ)^S.card := by
  rw [← cylinder S r]
  refine sum_congr rfl fun p _ => ?_
  apply if_congr _ rfl rfl
  exact forall_congr' fun i => forall_congr' fun e => by
    rw [reads,if_neg (mem_active.mp (d e)),Option.some.injEq]

end ClockNetwork.Records
