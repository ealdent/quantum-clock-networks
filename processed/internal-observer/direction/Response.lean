import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/- Real quadratic forms. Apply to both Cartesian components of each amplitude.
   a,b at the two command values on L, c,d on R. Group by target success on R. -/
namespace AutonomousResponse

def shifted (z a b c d : ℝ) : ℝ :=
  (8 + z)*(a^2 + b^2) + 8*c^2 + 42*d^2 - 10*a*b - 12*(a*c + b*d)

theorem matchingSquares (a b c d : ℝ) :
    shifted 0 a b c d = (15*a-20*c)^2/50 + 3*(2*b-14*d)^2/14 +
        (14*a-20*b)^2/56 := by
  unfold shifted
  ring

theorem lower (a b c d : ℝ) : 0 ≤ shifted 0 a b c d := by
  rw [matchingSquares]
  positivity

theorem kernel (a b c d : ℝ) : shifted 0 a b c d = 0 ↔
    ∃ u : ℝ, a = 20*u ∧ b = 14*u ∧ c = 15*u ∧ d = 2*u := by
  rw [matchingSquares]
  constructor
  · intro h
    have h₁ : (15*a-20*c)^2 = 0 := by
      nlinarith [sq_nonneg (2*b-14*d), sq_nonneg (14*a-20*b)]
    have h₂ : (2*b-14*d)^2 = 0 := by
      nlinarith [sq_nonneg (15*a-20*c), sq_nonneg (14*a-20*b)]
    have h₃ : (14*a-20*b)^2 = 0 := by
      nlinarith [sq_nonneg (15*a-20*c), sq_nonneg (2*b-14*d)]
    have u := sq_eq_zero_iff.mp h₁
    have v := sq_eq_zero_iff.mp h₂
    have w := sq_eq_zero_iff.mp h₃
    exact ⟨a/20, by ring, by linarith, by linarith, by linarith⟩
  · rintro ⟨u,rfl,rfl,rfl,rfl⟩
    ring

theorem mismatchSquares (a b c d : ℝ) :
    shifted 34 a b c d = 5*(a-b)^2 + (6*a-c)^2 + (6*b-d)^2 +
      a^2 + b^2 + 7*(c^2+d^2) + 34*d^2 := by
  unfold shifted
  ring

theorem falseWitness (a b c d : ℝ) :
    a^2+b^2+7*(c^2+d^2) ≤ shifted 34 a b c d := by
  rw [mismatchSquares]
  linarith [sq_nonneg (a-b), sq_nonneg (6*a-c), sq_nonneg (6*b-d), sq_nonneg d]

theorem mismatchKernel (a b c d : ℝ) (e : shifted 34 a b c d = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have h := falseWitness a b c d
  rw [e] at h
  have hy := sq_nonneg a
  have hz := sq_nonneg b
  have hu := sq_nonneg c
  have hv := sq_nonneg d
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply sq_eq_zero_iff.mp <;> linarith

theorem fixedWeights (a b c d : ℝ) (e : shifted 0 a b c d = 0) :
    229*c^2 = 225*(c^2+d^2) ∧ 596*a^2 = 400*(a^2+b^2) ∧
      825*(c^2+d^2) = 229*(a^2+b^2+c^2+d^2) := by
  obtain ⟨u,rfl,rfl,rfl,rfl⟩ := (kernel _ _ _ _).mp e
  constructor
  · ring
  constructor <;> ring

/- Exact leakage when forcing the undesired R branch. The correct branch is zero. -/
theorem forceOpposite (a b d : ℝ) :
    (20*a+14*b+2*d)^2 ≤ 600*(a^2+b^2+d^2) := by
  nlinarith [sq_nonneg (14*a-20*b), sq_nonneg (2*a-20*d), sq_nonneg (2*b-14*d)]

theorem forceGoal (a b c : ℝ) :
    (20*a+14*b+15*c)^2 ≤ 821*(a^2+b^2+c^2) := by
  nlinarith [sq_nonneg (14*a-20*b), sq_nonneg (15*a-20*c), sq_nonneg (15*b-14*c)]

/- No unique command bit is hidden in old memory. Reversible encoding, three bits. -/
abbrev Word := Bool × Bool × Bool
def code (w : Word) : Word :=
  if w.2.1 = w.2.2 ∧ w.1 ≠ w.2.1 then (!w.1, !w.2.1, !w.2.2) else w
def vote (w : Word) := if w.2.1 = w.2.2 then w.2.1 else w.1
def joint (f : Bool) (w : Word) (s : Bool) : Word × Bool :=
  (code w, s ^^ (f ^^ w.1))

theorem inverse : ∀ w, code (code w) = w := by
  intro w
  rcases w with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide
theorem read : ∀ w, vote (code w) = w.1 := by
  intro w
  rcases w with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide
theorem receipt : ∀ (f : Bool) (w : Word) (s b : Bool),
    (((vote (joint f w s).1 ^^ b) ^^ (joint f w s).2) = f) ↔ s = b := by
  intro f w
  rcases w with ⟨x,y,z⟩
  cases f <;> cases x <;> cases y <;> cases z <;> decide
theorem recover : ∀ (f : Bool) (w : Word) (s : Bool),
    (code (joint f w s).1, (joint f w s).2 ^^ (f ^^ vote (joint f w s).1)) = (w,s) :=
  by
  intro f w
  rcases w with ⟨x,y,z⟩
  cases f <;> cases x <;> cases y <;> cases z <;> decide
theorem endogenous : ∀ (f goal b : Bool) (w : Word),
    ((joint f w b).2 = goal ↔ w.1 = (f ^^ b ^^ goal)) := by
  intro f goal b w
  rcases w with ⟨x,y,z⟩
  cases f <;> cases goal <;> cases b <;> cases x <;> cases y <;> cases z <;> decide

#print axioms matchingSquares
#print axioms lower
#print axioms kernel
#print axioms mismatchSquares
#print axioms falseWitness
#print axioms mismatchKernel
#print axioms fixedWeights
#print axioms forceOpposite
#print axioms forceGoal
#print axioms inverse
#print axioms read
#print axioms receipt
#print axioms recover
#print axioms endogenous
end AutonomousResponse
