import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- The rows of the real exchange matrix are scaled by sqrt(2).
   The density calculation works entrywise, including for reduced inputs
   entangled with spectators. No condition on an old memory is used. -/
noncomputable section
namespace JTExchange

abbrev Index := Bool × Bool
abbrev Mat := Index → Index → ℝ

def u (x y : Index) : ℝ :=
  if x.1 = y.2 then (if x.2 && y.1 then -1 else 1) else 0

def dot (f g : Index → ℝ) :=
  f (false,false)*g (false,false) + f (false,true)*g (false,true) +
  f (true,false)*g (true,false) + f (true,true)*g (true,true)

theorem rows (x y : Index) : dot (u x) (u y) = (if x=y then 2 else 0) := by
  rcases x with ⟨_|_,_|_⟩ <;> rcases y with ⟨_|_,_|_⟩ <;> norm_num [dot,u]

theorem cols (x y : Index) : dot (fun i => u i x) (fun i => u i y) =
    (if x=y then 2 else 0) := by
  rcases x with ⟨_|_,_|_⟩ <;> rcases y with ⟨_|_,_|_⟩ <;> norm_num [dot,u]

def diagonal (m : Mat) (i : Index) :=
  dot (u i) (fun j => dot (m j) (u i))/2

def yes (m : Mat) := diagonal m (false,false) + diagonal m (true,false)
def tr (m : Mat) := m (false,false) (false,false) + m (false,true) (false,true)
                 + m (true,false) (true,false) + m (true,true) (true,true)
def interference (m : Mat) := m (false,false) (true,false) + m (true,false) (false,false)
                         + m (false,true) (true,true) + m (true,true) (false,true)
def pinch (m : Mat) : Mat := fun i j => if i.1 = j.1 then m i j else 0

theorem read (m : Mat) : yes m = (tr m + interference m)/2 := by
  norm_num [yes,diagonal,dot,u,tr,interference]
  ring

theorem erased (m : Mat) : yes (pinch m) = tr m / 2 := by
  rw [read]
  norm_num [pinch,tr,interference]

theorem score (m : Mat) :
    (yes m + (1-yes (pinch m)))/2 = 1/2 + interference m/4 := by
  rw [read,erased]
  ring

/-- The normalized difference of the two diagonal blocks is tested by
    a binary which-path observable. The variance inequality is the input. -/
theorem complement (c d : ℝ)
    (variance : ∀ a b : ℝ, (a*c+b*d)^2 ≤ a^2+b^2) : c^2+d^2 ≤ 1 := by
  have h : (c^2+d^2)^2 ≤ c^2+d^2 := by
    simpa only [pow_two] using variance c d
  nlinarith

theorem perfect_record (c : ℝ) (h : c^2+(1:ℝ)^2 ≤ 1) : c = 0 := by
  nlinarith

theorem example_mixed :
    (3/5:ℝ)^2+(3/5:ℝ)^2 < 1 ∧
    (1/2:ℝ)+(3/5)/4 = 13/20 ∧ (1+(3/5:ℝ))/2 = 4/5 := by
  norm_num

/-- In the basis of the monitored alternatives. -/
def family (c b : ℝ) (i j : Index) : ℝ :=
  if i.2 ≠ j.2 then 0 else if i.1 ≠ j.1 then c/4
  else if i.1 = i.2 then (1+b)/4 else (1-b)/4

theorem memory (c b : ℝ) (i j : Bool) :
    family c b (false,i) (false,j) + family c b (true,i) (true,j) =
      if i = j then 1/2 else 0 := by
  cases i <;> cases j <;> norm_num [family] <;> ring

theorem report (c b : ℝ) :
    tr (family c b) = 1 ∧ yes (family c b) = (1+c)/2 ∧
      yes (pinch (family c b)) = 1/2 ∧
      family c b (false,false) (false,false) + family c b (true,true) (true,true) =
      (1+b)/2 := by
  rw [read, erased]
  norm_num [tr, interference, family]
  repeat' apply And.intro
  all_goals ring

/-- Strictly positive quadratic form of each memory block of the
    four-state example, scaled by 20. Also applies to imaginary parts. -/
theorem positive_block (x y : ℝ) (nz : x ≠ 0 ∨ y ≠ 0) :
    0 < 8*x^2 + 6*x*y + 2*y^2 := by
  rcases nz with h|h
  · nlinarith only [sq_pos_of_ne_zero h, sq_nonneg (3*x+2*y)]
  · nlinarith only [sq_pos_of_ne_zero h, sq_nonneg (8*x+3*y)]

/-- Unread projection reproduced by a fair mixed control of
    identity versus a relative sign. -/
theorem mixed_control (m : Mat) (i j : Index) :
    pinch m i j = (m i j + (if i.1 then -1 else 1) * m i j *
                   (if j.1 then -1 else 1))/2 := by
  rcases i with ⟨_|_,a⟩ <;> rcases j with ⟨_|_,b⟩ <;> norm_num [pinch]

#print axioms rows
#print axioms cols
#print axioms read
#print axioms erased
#print axioms score
#print axioms complement
#print axioms perfect_record
#print axioms example_mixed
#print axioms memory
#print axioms report
#print axioms positive_block
#print axioms mixed_control
end JTExchange
