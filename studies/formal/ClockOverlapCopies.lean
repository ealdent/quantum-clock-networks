import Formal.ClockOverlapRoles

/-! Scope of the one-pair statement. Two independent pairs sharing
the same unknown bank convention can reveal the size of a bias.
Exchanging their banks independently would destroy this test. -/
noncomputable section
namespace ClockNetwork.Overlap.Pair
open Wire Resident Finset
variable {n : ℕ} {i j : Fin n}

def sameResult (i j : Fin n) (x y u v : Word n) :=
  (agree i j x y == agree i j u v) && (agree i j y x == agree i j v u)

theorem simultaneous (i j : Fin n) (x y u v : Word n) :
    sameResult i j y x v u = sameResult i j x y u v := by
  simp [sameResult,Bool.and_comm]

theorem independent (ne : i ≠ j) (x : Word n) :
    let y := lift (quarter i j) x
    sameResult i j x y x y = true ∧ sameResult i j y x x y = false := by
  simp [sameResult,(positive ne x).1,(positive ne x).2]

def rate (p : ℝ) := p^2 + (1-p)^2

theorem repeat_test (ne : i ≠ j) (f : Word n → ℂ) (p : ℝ) (x u : Word n) :
    let K := pairs f (quarter i j) p
    (∑ y, ∑ v, if sameResult i j x y u v then K x y * K u v else 0) =
      rate p * weight f x * weight f u := by
  let K := pairs f (quarter i j) p
  let slice (z : Word n) (b : Bool) (w : Word n) := if agree i j z w = b then K z w else 0
  have point (y v) : (if sameResult i j x y u v then K x y * K u v else 0) =
      slice x true y * slice u true v + slice x false y * slice u false v := by
    by_cases a : K x y = 0
    · simp [slice,a]
    by_cases b : K u v = 0
    · simp [slice,b]
    simp only [slice,sameResult,exchange ne f p x y a,exchange ne f p u v b]
    cases agree i j x y <;> cases agree i j u v <;> simp
  have calcSum (b : Bool) :
      (∑ y, ∑ v, slice x b y * slice u b v) =
      ((if b then p else 1-p) * weight f x) * ((if b then p else 1-p) * weight f u) := by
    rw [← one_read ne,← one_read ne,sum_mul]
    exact sum_congr rfl fun y _ => (mul_sum _ _ _).symm
  change (∑ y, ∑ v, if sameResult i j x y u v then K x y * K u v else 0) = _
  simp only [point,sum_add_distrib,calcSum,rate]
  norm_num
  ring

theorem ambiguity (p q : ℝ) : rate p = rate q ↔ p = q ∨ p = 1-q := by
  rw [← sub_eq_zero,show rate p - rate q = 2 * ((p-q)*(p-(1-q))) by unfold rate; ring]
  simp [mul_eq_zero,sub_eq_zero]

end ClockNetwork.Overlap.Pair
