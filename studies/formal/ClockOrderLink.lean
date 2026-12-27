import Formal.ClockOrderBound
import Formal.ClockOrderEcho

/-!
Evaluate both marginals of the order game on the clock circuit. The only
conditioning is on input settings. The relay test sums over Charlie's results,
and the Bell test accepts all lab reports.
-/
noncomputable section
namespace ClockNetwork.OrderLink
open OrderBound OrderEcho

/-- Joint probability of b,c and a specified event on the two lab outputs,
at fixed input settings x₁,x₂,y,z. -/
abbrev Law := Bool → Bool → Bool → Bool → Bool → Bool → (Bool × Bool → Bool) → ℝ

def report (p : Law) (b x u a z : Bool) : ℝ :=
  let x₁ := if b then u else x
  let x₂ := if b then x else u
  let f := fun i : Bool × Bool => if b then i.1 == a else i.2 == a
  p x₁ x₂ false z b false f + p x₁ x₂ false z b true f

def fromLaw (p : Law) : Game where
  g := fun b x u a => (report p b x u a false + report p b x u a true)/2
  h := fun y z b c => p false false y z b c (fun _ => true)

def game (v r s : ℝ) : Game := fromLaw (probability v r s)

theorem report_law (v r s : ℝ) (b x u a z : Bool) :
    report (probability v r s) b x u a z = if a = x then 1/2 else 0 := by
  cases b <;> by_cases h : a = x <;>
    simp [report, probability, route, firstLab, secondLab, effect, sign, h, Ne.symm] <;> ring

theorem g_law (v r s : ℝ) (b x u a : Bool) :
    (game v r s).g b x u a = if a = x then 1/2 else 0 := by
  simp only [game, fromLaw, report_law]
  ring

theorem h_law (v r s : ℝ) (y z b c : Bool) :
    (game v r s).h y z b c =
      (1 + sign b * sign c * (if y then sign z * (v*s) else r))/4 := by
  have hz : sign false = 1 := rfl
  have ho : sign true = -1 := rfl
  cases y <;>
    simp [game, fromLaw, probability, route, firstLab, secondLab, effect, hz, ho] <;> ring

theorem valid {v r s : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (hv : 0 ≤ v*s) (hv' : v*s ≤ 1) :
    Valid (game v r s) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro y z b c
    rw [h_law]
    cases y <;> cases z <;> cases b <;> cases c <;> norm_num [sign] <;> linarith
  · intro y z
    simp only [h_law, sign, Bool.false_eq_true, if_false, if_true]
    ring
  · intro y b
    simp only [bob, h_law, sign, Bool.false_eq_true, if_false, if_true]
    ring
  · intro z c
    simp only [h_law, sign, Bool.false_eq_true, if_false, if_true]
    ring
  · intro b x u a
    rw [g_law]
    split <;> norm_num
  · intro b x u
    cases x <;> norm_num [g_law, bob, h_law, sign] <;> ring

theorem guess_eq (v r s : ℝ) : guess (game v r s) = 1 := by
  norm_num [guess, side, g_law]

theorem score_eq (v r s : ℝ) : OrderBound.score (game v r s) = OrderEcho.score v r s := by
  rw [OrderBound.score, guess_eq]
  unfold chsh game fromLaw OrderEcho.score win
  simp only [Bool.and_false, Bool.and_true, Bool.not_true, Bool.not_false]
  ring

theorem no_order {v r s : ℝ} (h : 1 < r + v*s) : ¬ DefiniteOrder (game v r s) := by
  intro e
  have bound := definite_order e
  rw [score_eq, prediction] at bound
  linarith

end ClockNetwork.OrderLink
