import SplitSemiWick

/-! # Simultaneous dilation of zero-background Wick coordinates -/
noncomputable section
namespace ADM.Split.Semi
open SplitLimit SplitWick Finset
open scoped BigOperators
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

variable {n : ℕ} {κ A : Type} [Ring A] [Algebra ℂ A]

/-- Each Wick contraction removes two letters and contributes two powers of d. -/
theorem displaced_zero_word (G : Family (Addr n κ) A) (d : ℝ) (l : List (Addr n κ)) :
    (displaced G 0 d).W l = (d : ℂ)^l.length • G.W l := by
  suffices ∀ k : ℕ, ∀ s : List (Addr n κ), s.length ≤ k →
      (displaced G 0 d).W s = (d : ℂ)^s.length • G.W s from this _ _ le_rfl
  intro k
  induction k with
  | zero =>
    intro s hs
    simp [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hs)]
  | succ k ih =>
    rintro (_ | ⟨a,s⟩) hs
    · simp
    have h := Nat.le_of_succ_le_succ hs
    rw [Family.W_cons, Family.W_cons, displaced_φ, Pi.zero_apply, Complex.ofReal_zero,
      zero_smul, zero_add, ih s h, smul_mul_assoc, mul_smul_comm, smul_smul,
      List.length_cons, smul_sub, ← pow_succ']
    congr 1
    rw [contract, contract, ← slots_smul]
    apply slots_congr
    intro b r hr
    rw [displaced_C, ih r ((cut_info hr).2.1.le.trans h), smul_smul, smul_smul]
    obtain ⟨u, v, rfl, rfl⟩ := cut_iff.mp hr
    rw [show (u ++ b :: v).length + 1 = 2 + (u ++ v).length by simp; omega, pow_add]
    congr 1
    ring

/-- Zero-coefficient placeholders can have any length. -/
theorem displaced_zero_wick (G : Family (Addr n κ) A) (d : ℝ) {P : Chart n κ} {k : ℕ}
    (h : P.On (fun l => l.length = k)) :
    P.wick (displaced G 0 d) = (d : ℂ)^k • P.wick G := by
  rw [Block.wick, Block.wick, Finset.smul_sum]
  refine sum_congr rfl fun i hi => ?_
  by_cases hc : P.c i = 0
  · simp [hc]
  rw [displaced_zero_word, h i hi hc, smul_comm]

#print axioms displaced_zero_word
#print axioms displaced_zero_wick

end ADM.Split.Semi
