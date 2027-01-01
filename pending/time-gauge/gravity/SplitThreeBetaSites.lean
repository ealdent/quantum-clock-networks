import SplitThreeBetaTop

/-! # The shifted metric and all derivative samples miss the momentum site -/
noncomputable section
namespace ADM.Split.Three
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1050000
set_option maxRecDepth 3000

namespace BetaTest
variable {n : ℕ} {x : Cell n}


private theorem move_neq (hn : 20 ≤ n) {k : Offset} (i : I)
    (h₁ : -20 ≤ k i) (h₂ : k i ≤ 20) (h₃ : k i ≠ 0) : x + rot n k ≠ x := by
  intro h
  have hz : rot n k = 0 := add_left_cancel (h.trans (add_zero _).symm)
  exact h₃ (mod_small hn (m:=0) (by rw [Int.cast_zero]; exact congrFun hz i)
    (by simpa only [sub_zero] using h₁) (by simpa only [sub_zero] using h₂))

private theorem far_neq (hn : 20 ≤ n) {y : Cell n} (hf : Far x y) : y ≠ x := by
  rintro rfl
  exact no_overlap hn hf (close_self _) (close_self _)

theorem arm_neq (hn : 20 ≤ n) (x : Cell n) (i : I) :
    x + rot n (arm i r1 n) ≠ x ∧ x + rot n (-arm i r1 n) ≠ x := by
  constructor <;> apply move_neq hn i <;> simp [arm,r1,Radius.fixed]

variable {u : Raw n} {s : Cell n}

private theorem field_off (hu : Supported x u) (hs : s ≠ x) (t : ℝ) (i j : I) :
    read (line u (diagStep n) t) s (.field ((i,j),false)) = t * delta i j := by
  change u (s,(i,j),false) + t * delta i j = _
  rw [hu _ hs,zero_add]

theorem metric_off (hu : Supported x u) (hs : s ≠ x) (t : ℝ) (i j : I) :
    read (line u (diagStep n) t) s (q i j) = t * delta i j := by
  let w := line u (diagStep n) t
  change read w s (.coeff (half R)) *
    (read w s (.field ((i,j),false)) + read w s (.field ((j,i),false))) = _
  unfold w
  rw [read_half,field_off hu hs,field_off hu hs,delta_sym j i]
  ring

theorem moved_on (hn : 20 ≤ n) (hu : Supported x u) (t : ℝ) (i j : I) :
    read (line u (diagStep n) t) x (moved i j) = t * delta i j := by
  rw [read_moved]
  exact metric_off hu (move_neq (k:=eight.steps n) hn 0 (by change (-20:ℤ) ≤ 8; decide)
    (by change (8:ℤ) ≤ 20; decide) (by change (8:ℤ) ≠ 0; decide)) _ _ _

theorem movedD_on (hn : 20 ≤ n) (hu : Supported x u) (t : ℝ) (k i j : I) :
    read (line u (diagStep n) t) x (movedD k i j) = 0 := by
  let y := movedSite x
  let w := line u (diagStep n) t
  have h : eight.steps n 0 = 8 := rfl
  have hp : y + rot n (arm k r1 n) ≠ x :=
    far_neq hn (moved_far x h (arms_short n k).1)
  have hm : y + rot n (-arm k r1 n) ≠ x :=
    far_neq hn (moved_far x h (arms_short n k).2)
  have hz (a b : I) : read w y (.step (.diff k r1) (.field ((a,b),false))) = 0 := by
    unfold w
    rw [read_diff,field_off hu hp,field_off hu hm,sub_self,mul_zero]
  rw [read_movedD]
  change read w y (.coeff (half R)) *
    (read w y (.step (.diff k r1) (.field ((i,j),false))) +
      read w y (.step (.diff k r1) (.field ((j,i),false)))) = _
  rw [hz,hz,add_zero,mul_zero]

#print axioms arm_neq
#print axioms metric_off
#print axioms moved_on
#print axioms movedD_on
end BetaTest
end ADM.Split.Three
