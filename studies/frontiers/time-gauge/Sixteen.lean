import Frontiers.time_gauge.extensions.DoubleValue

/-! Sixteen fixed rank-two projections suffice for a strict separation.
A quarter-turn net captures at least 1/√2 of any complex amplitude.
No assumption that the independent source matches the populations. -/
namespace SizeTest
open Complex SizeRead
noncomputable section

def axis (k : Bool) : ℂ := if k then I else 1
def turn (k s : Bool) := if s then -axis k else axis k
def label (j : Bool) : Fin 3 := if j then 2 else 0

theorem turn_unit (k s : Bool) : ‖turn k s‖ = 1 := by
  cases k <;> cases s <;> simp [axis,turn]

theorem half (x y : ℝ) (h : y^2 ≤ x^2) {z : ℂ}
    (r : ‖z‖^2 = x^2 + y^2) : ‖z‖ ≤ Real.sqrt 2 * |x| := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_abs,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  linarith

theorem quadrant (z : ℂ) : ∃ k s, Real.sqrt 2 * (star (turn k s) * z).re ≤ -‖z‖ := by
  have r : ‖z‖^2 = z.re^2 + z.im^2 := by rw [Complex.sq_norm,normSq_apply,sq,sq]
  have major : ∃ k, ‖z‖ ≤ Real.sqrt 2 * |(star (axis k) * z).re| := by
    rcases le_total (z.im^2) (z.re^2) with e|e
    · exact ⟨false,by simpa [axis] using half z.re z.im e r⟩
    · rw [add_comm] at r
      exact ⟨true,by simpa [axis] using half z.im z.re e r⟩
  obtain ⟨k,a⟩ := major
  rcases le_total (star (axis k) * z).re 0 with e|e
  · rw [abs_of_nonpos e,mul_neg] at a
    refine ⟨k,false,?_⟩
    simp only [turn,Bool.false_eq_true,if_false]
    linarith
  · rw [abs_of_nonneg e] at a
    refine ⟨k,true,?_⟩
    rw [turn,if_pos rfl,star_neg,neg_mul,neg_re,mul_neg]
    exact neg_le_neg a

def loss (b : Triple) := min (pop b 1 * pop b 0) (pop b 1 * pop b 2)
abbrev Setting := Bool × Bool × Bool × Bool

def witness (p : Setting) : Test :=
  let v := turn p.2.1 p.2.2.1
  if p.2.2.2 then double (label p.1) (-v) (-1)
  else double (label p.1) v 1

theorem all_full (p : Setting) :
    Allowed (witness p) ∧ ‖gain (witness p)‖ = Real.sqrt 2 / 2 := by
  obtain ⟨j,k,s,b⟩ := p
  have e : label j ≠ 1 := by cases j <;> decide
  cases b
  · exact full e (turn_unit k s) norm_one
  · exact full e (by rw [norm_neg,turn_unit]) (by rw [norm_neg,norm_one])

theorem small_side (ρ : LocalState) :
    ∃ j, ‖ρ 1 (label j)‖^2 ≤ ‖ρ 1 0 * ρ 1 2‖ := by
  rw [norm_mul]
  rcases le_total ‖ρ 1 0‖ ‖ρ 1 2‖ with h|h
  · exact ⟨false,by rw [sq]; exact mul_le_mul_of_nonneg_left h (norm_nonneg _)⟩
  · exact ⟨true,by rw [sq]; exact mul_le_mul_of_nonneg_right h (norm_nonneg _)⟩

theorem discrepancy {b : Triple} (n : b ≠ 0) {ρ : LocalState} (h : density ρ) :
    ∃ p, loss b ≤ |expect (witness p) (residue ρ b)| := by
  obtain ⟨j,a⟩ := small_side ρ
  obtain ⟨k,s,e⟩ := quadrant (ρ 1 0 * ρ 1 2)
  have cap : loss b ≤ pop b 1 * pop b (label j) := by
    cases j
    · exact min_le_left _ _
    · exact min_le_right _ _
  let p : Setting := (j,k,s,false)
  let q : Setting := (j,k,s,true)
  have diff : expect (witness p) (residue ρ b) - expect (witness q) (residue ρ b) ≤
      -2 * loss b := by
    change expect (double (label j) (turn k s) 1) _ -
      expect (double (label j) (-(turn k s)) (-1)) _ ≤ _
    rw [double_difference h n]
    linarith
  by_contra! bad
  have f := abs_lt.mp (bad p)
  have g := abs_lt.mp (bad q)
  linarith

end
end SizeTest
