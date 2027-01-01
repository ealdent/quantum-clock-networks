import SplitFlatGramWick

/-! # Orthogonal separated packets on the periodic lattice -/
noncomputable section
namespace ADM.Split.FlatPair
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat
open scoped BigOperators Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 950000
set_option maxRecDepth 3000

variable {n : ℕ}

private theorem shifted_ne (hn : 20 ≤ n) (x : Cell n) (k : Offset)
    (h₁ : -20 ≤ k 0) (h₂ : k 0 ≤ 20) (h₃ : k 0 ≠ 0) : x + rot n k ≠ x := by
  intro h
  have hz : rot n k = 0 := add_left_cancel (h.trans (add_zero _).symm)
  exact h₃ (mod_small hn (m := 0) (by rw [Int.cast_zero]; exact congrFun hz 0)
    (by simpa only [sub_zero] using h₁) (by simpa only [sub_zero] using h₂))

private theorem step_ne (hn : 20 ≤ n) (x : Cell n) : jump x ≠ x := by
  unfold jump
  apply shifted_ne hn <;> norm_num

private theorem two_steps_ne (hn : 20 ≤ n) (x : Cell n) : jump (jump x) ≠ x := by
  rw [jump, jump, add_assoc, ← rot_add]
  apply shifted_ne hn <;> norm_num

theorem packet_gram (hn : 20 ≤ n) (x y : Cell n) :
    Grid.gram (packet x) (packet y) = if x = y then (count n : ℂ)^2 else 0 := by
  rw [packet, packet, Module.End.mul_apply, Module.End.mul_apply, gram_test, gram_test]
  change vacuum (test (jump x) * (test x * (test y * test (jump y)))) = _
  rw [test_four]
  simp only [test_two]
  by_cases h : x = y
  · subst y
    simp [step_ne hn x, pow_two]
  by_cases k : jump x = y
  · subst y
    simp [h, (two_steps_ne hn x).symm, step_ne hn x]
  simp [h, k, step_ne hn x]

#print axioms packet_gram

end ADM.Split.FlatPair
