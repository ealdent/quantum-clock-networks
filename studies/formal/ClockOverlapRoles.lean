import Formal.ClockOverlapReduced

/-! An actual separating test as soon as the two banks are given
distinguishable physical roles. The roles are spatial input labels.
There is no warrant to interpret either one as an earlier occasion. -/
noncomputable section
namespace ClockNetwork.Overlap.Pair
open Wire Resident Finset Classical
variable {n : ℕ} {i j : Fin n}

def agree (i j : Fin n) (x y : Word n) := decide (x.flags j = y.flags i)

theorem positive (ne : i ≠ j) (x : Word n) :
    agree i j x (lift (quarter i j) x) = true ∧
    agree i j (lift (quarter i j) x) x = false := by
  simp [agree,lift,quarter,ne]

theorem negative (ne : i ≠ j) (x : Word n) :
    agree i j x ((lift (quarter i j)).symm x) = false ∧
    agree i j ((lift (quarter i j)).symm x) x = true := by
  simp [agree,lift,quarter,ne]

/-- This test has opposite outcomes under bank exchange on *every*
supported word. The sites may be immediate neighbours. -/
theorem exchange (ne : i ≠ j) (f : Word n → ℂ) (p : ℝ) (x y : Word n)
    (seen : pairs f (quarter i j) p x y ≠ 0) :
    agree i j y x = !agree i j x y := by
  by_cases u : lift (quarter i j) x = y
  · subst y
    rw [(positive ne x).1,(positive ne x).2]; rfl
  by_cases v : (lift (quarter i j)).symm x = y
  · subst y
    rw [(negative ne x).1,(negative ne x).2]; rfl
  simp [pairs,u,v] at seen

theorem one_read (ne : i ≠ j) (f : Word n → ℂ) (p : ℝ) (x : Word n) (b : Bool) :
    (∑ y, if agree i j x y = b then pairs f (quarter i j) p x y else 0) =
      (if b then p else 1-p) * weight f x := by
  have e (a : Word n) (c : ℝ) :
      (∑ y, if agree i j x y = b then (if a = y then c else 0) else 0) =
        if agree i j x a = b then c else 0 := by
    rw [sum_eq_single a]
    · simp
    · intro y _ ne; simp [Ne.symm ne]
    · simp
  have split (y) (u v : ℝ) : (if agree i j x y = b then u + v else 0) =
      (if agree i j x y = b then u else 0) + (if agree i j x y = b then v else 0) := by
    split <;> simp
  simp only [pairs,split,sum_add_distrib,e,(positive ne x).1,(negative ne x).1]
  cases b <;> simp

theorem distinguish (ne : i ≠ j) {f : Word n → ℂ} (k : (device n).Fit f)
    {p : ℝ} (lo : 0 ≤ p) (hi : p ≤ 1) :
    let u := superpose (graph f (quarter i j)) p
    (∑ x, ∑ y, if agree i j x y then Complex.normSq (u (x,y)) else 0) =
      p * Law.mass f := by
  dsimp only
  simp_rw [born k ne lo hi,one_read ne]
  simp [Law.mass,weight,mul_sum]

end ClockNetwork.Overlap.Pair
