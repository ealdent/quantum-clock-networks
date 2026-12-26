import Mathlib.Algebra.Algebra.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/- Blocks of a constraint between different dial readings, as elements
   of the system's operator algebra A. `Rigid.seen` shows that a constraint
   with a frame in which the clock is free has blocks of the form used
   here. A walk p lists readings. It is not a succession in time. -/
namespace DialLoop
variable {κ 𝕜 A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A]

/-- Block between readings k and l of a free constraint seen through g. -/
def block (h : κ → κ → 𝕜) (g : κ → Aˣ) (l k : κ) : A :=
  h l k • ((↑(g l)⁻¹ : A) * ↑(g k))

/-- Product of the blocks along a walk. -/
def along (B : κ → κ → A) (p : ℕ → κ) : ℕ → A
  | 0 => 1
  | n+1 => B (p (n+1)) (p n) * along B p n

/-- Product of the clock matrix elements along the same walk. -/
def weight (h : κ → κ → 𝕜) (p : ℕ → κ) : ℕ → 𝕜
  | 0 => 1
  | n+1 => h (p (n+1)) (p n) * weight h p n

/-- Along any walk the frames cancel except at the two ends. -/
theorem path (h : κ → κ → 𝕜) (g : κ → Aˣ) (p : ℕ → κ) (n : ℕ) :
    along (block h g) p n = weight h p n • ((↑(g (p n))⁻¹ : A) * ↑(g (p 0))) := by
  induction n with
  | zero => simp [along, weight]
  | succ n ih =>
    rw [along, ih, weight, block, smul_mul_smul_comm]
    congr 1
    rw [mul_assoc, Units.mul_inv_cancel_left]

/-- **Flatness.** Around every closed walk the blocks of a constraint
    with a free clock multiply to a number. -/
theorem loop (h : κ → κ → 𝕜) (g : κ → Aˣ) (p : ℕ → κ) (n : ℕ) (closed : p n = p 0) :
    along (block h g) p n = weight h p n • (1 : A) := by
  rw [path, closed, Units.inv_mul]

theorem along_congr (B B' : κ → κ → A) (p : ℕ → κ) (n : ℕ)
    (same : ∀ m, m < n → B (p (m+1)) (p m) = B' (p (m+1)) (p m)) :
    along B p n = along B' p n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [along, along, same n (Nat.lt_succ_self n),
      ih (fun m hm => same m (Nat.lt_succ_of_lt hm))]

/-- **Obstruction.** One closed walk whose block product is not a number
    excludes every frame in which the clock is free. -/
theorem obstruction (B : κ → κ → A) (p : ℕ → κ) (n : ℕ) (closed : p n = p 0)
    (bad : ∀ c : 𝕜, along B p n ≠ c • (1 : A)) :
    ¬ ∃ (h : κ → κ → 𝕜) (g : κ → Aˣ),
        ∀ m, m < n → B (p (m+1)) (p m) = block h g (p (m+1)) (p m) := by
  rintro ⟨h, g, same⟩
  exact bad (weight h p n) (by rw [along_congr B (block h g) p n same, loop h g p n closed])

/-- On a line of readings, the frame built by undoing the blocks one
    after another. -/
def lineFrame (a : ℕ → Aˣ) : ℕ → Aˣ
  | 0 => 1
  | k+1 => lineFrame a k * (a k)⁻¹

/-- **A line has no loops.** Invertible blocks between neighbouring
    readings of a line always have the form of a free clock seen through
    a frame. -/
theorem line (a : ℕ → Aˣ) (k : ℕ) :
    (↑(a k) : A) = (↑(lineFrame a (k+1))⁻¹ : A) * ↑(lineFrame a k) := by
  rw [lineFrame, mul_inv_rev, inv_inv, Units.val_mul, mul_assoc, Units.inv_mul, mul_one]

theorem line_back (a : ℕ → Aˣ) (k : ℕ) :
    (↑(a k)⁻¹ : A) = (↑(lineFrame a k)⁻¹ : A) * ↑(lineFrame a (k+1)) := by
  rw [lineFrame, Units.val_mul, ← mul_assoc, Units.inv_mul, one_mul]

/-- **The loop test cannot fail on a line.** Let the block one step up
    the line be invertible and the block one step down be a number times
    its inverse. Then every closed walk by single steps has a block
    product that is a number. -/
theorem line_loop (a : ℕ → Aˣ) (c : ℕ → 𝕜) (B : ℕ → ℕ → A)
    (up : ∀ k, B (k+1) k = ↑(a k)) (down : ∀ k, B k (k+1) = c k • (↑(a k)⁻¹ : A))
    (p : ℕ → ℕ) (n : ℕ) (near : ∀ m, m < n → p (m+1) = p m + 1 ∨ p m = p (m+1) + 1)
    (closed : p n = p 0) : ∃ w : 𝕜, along B p n = w • (1 : A) := by
  let h : ℕ → ℕ → 𝕜 := fun l k => if l = k + 1 then 1 else if k = l + 1 then c l else 0
  refine ⟨weight h p n, ?_⟩
  rw [along_congr B (block h (lineFrame a)) p n ?_, loop h (lineFrame a) p n closed]
  intro m hm
  rcases near m hm with e | e
  · rw [e, up, block, ← line]
    simp [h]
  · rw [e, down, block, ← line_back]
    simp only [h]
    rw [if_neg (by omega), if_true]

/-! A three-reading dial and a two-level system. The blocks are the
    identity, an exchange and a sign. Each one alone is a legitimate
    step of a free clock. Together they are not. -/
section example_
open Matrix

def X : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 1, 0]
def Z : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, -1]

def B3 (l k : Fin 3) : Matrix (Fin 2) (Fin 2) ℚ :=
  if l = 1 ∧ k = 0 then 1 else if l = 2 ∧ k = 1 then X else if l = 0 ∧ k = 2 then Z else 0

def round (n : ℕ) : Fin 3 := Fin.ofNat 3 n

theorem turn : along B3 round 3 = !![0, 1; -1, 0] := by
  have e : along B3 round 3 = Z * (X * (1 * 1)) := by
    simp [along, B3, round, Fin.ofNat]
  rw [e]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [X, Z, Matrix.mul_apply, Fin.sum_univ_two]

/-- No description that keeps this dial has a free clock. -/
theorem curved :
    ¬ ∃ (h : Fin 3 → Fin 3 → ℚ) (g : Fin 3 → (Matrix (Fin 2) (Fin 2) ℚ)ˣ),
        ∀ m, m < 3 → B3 (round (m+1)) (round m) = block h g (round (m+1)) (round m) := by
  apply obstruction B3 round 3 (by decide)
  intro c e
  rw [turn] at e
  have a := congrFun (congrFun e 0) 1
  simp at a

end example_

#print axioms path
#print axioms loop
#print axioms along_congr
#print axioms obstruction
#print axioms line
#print axioms line_loop
#print axioms turn
#print axioms curved
end DialLoop
