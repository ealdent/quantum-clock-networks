import Formal.ClockBlindCostEntry

/-!
Balance lets us remove a pair of opposite label changes at a time. All remaining diagonal entries can be kept individually.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BlindCost
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BlindFrame (oddPart plane localEntry rotated charge mid antisym)
open PortPoly (Lab Wins amplitude)
open LagMoment (Terms)
open PortRead (gain)
open scoped Matrix ComplexConjugate Real
variable {I : Type} [Fintype I] {i j k l n m a b : ℕ} {p q t u : ℝ}
variable {f g : ℝ → ℝ → ℝ} {F G : ℝ → ℝ → ℂ} {c z : ℂ} {x y : Lab}
variable {s w : Fin 3}
variable {d : I → Fin 3} {U V : I → Lab} {B : Finset I}

omit [Fintype I] in
theorem find_pair {u v : I → ℕ} (h : ∑ i ∈ B, u i = ∑ i ∈ B, v i)
    (e : ¬ ∀ i ∈ B, u i = v i) :
    ∃ i ∈ B, v i < u i := by
  by_contra! k
  apply e
  intro i q
  exact (k i q).eq_or_lt.resolve_right (fun r => h.not_lt (sum_lt_sum k ⟨i,q,r⟩))

omit [Fintype I] in
theorem diagonal (d : I → Fin 3) (h : ∀ i ∈ B, charge (U i) = charge (V i)) :
    Form B.card (fun p t => ∏ i ∈ B, entry (d i) (U i) (V i) p t) := by
  induction B using Finset.induction_on with
  | empty => simpa using constant 1 0
  | @insert i B u ih =>
    simp only [forall_mem_insert] at h
    simp only [prod_insert u,card_insert_of_notMem u]
    rw [Nat.add_comm]
    exact (single _ h.1).mul (ih h.2)

theorem equal_charge (h : charge x < charge y) : charge x = 0 ∧ charge y = 1 := by
  unfold BlindFrame.charge at *
  split_ifs at * <;> omega

omit [Fintype I] in
theorem matched (d : I → Fin 3)
    (h : ∑ i ∈ B, charge (U i) = ∑ i ∈ B, charge (V i)) :
    Form B.card (fun p t => ∏ i ∈ B, entry (d i) (U i) (V i) p t) := by
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    by_cases e : ∀ i ∈ B, charge (U i) = charge (V i)
    · exact diagonal d e
    obtain ⟨i,r,a⟩ := find_pair h e
    obtain ⟨j,v,b⟩ := find_pair h.symm (fun q => e (fun i g => (q i g).symm))
    have c : j ≠ i := by intro w;subst j;exact a.not_gt b
    have q : j ∈ B.erase i := mem_erase.mpr ⟨c,v⟩
    have l : ∑ z ∈ (B.erase i).erase j, charge (U z) =
        ∑ z ∈ (B.erase i).erase j, charge (V z) := by
      rw [← B.sum_erase_add _ r,← B.sum_erase_add (fun i => charge (V i)) r,
        ← (B.erase i).sum_erase_add _ q,← (B.erase i).sum_erase_add (fun i => charge (V i)) q] at h
      obtain ⟨x,y⟩ := equal_charge a
      obtain ⟨z,w⟩ := equal_charge b
      omega
    have m := ih _ ((erase_ssubset q).trans (erase_ssubset r)) l
    apply (((coupled (d i) (d j) a b).mul m).raise (by
      have := card_erase_add_one r
      have := card_erase_add_one q
      omega)).agree
    intro p _ t
    rw [← mul_prod_erase B _ r,← mul_prod_erase (B.erase i) _ q,mul_assoc]

end ClockNetwork.BlindCost
