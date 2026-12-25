import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/- The source spectrum is computed in each fixed memory and
   spectator label block. The marker's two signs are diagonal
   in the phase-control basis. -/
noncomputable section
namespace OldBit

def wt (t k j : ℝ) := (1+t*k*j)/8

/-- Memory sign j, extra spectator k. Matrix entries at marker labels. -/
def density (c b t k j : ℝ) (x y : Bool) :=
  wt t k j * (if x = y then (if x then 1-c else 1+c) else b*j)

theorem trace_spectator (c b t j : ℝ) (x y : Bool) :
    density c b t 1 j x y + density c b t (-1) j x y =
    (if x = y then (if x then 1-c else 1+c) else b*j)/4 := by
  unfold density wt
  ring

theorem pinching (c b t k j : ℝ) (x y : Bool) :
    (density c b t k j x y + density c b t k j (!x) (!y))/2 =
    density 0 b t k j x y := by
  cases x <;> cases y <;> norm_num [density] <;> ring

theorem memory (c b t k j : ℝ) :
    density c b t k j false false + density c b t k j true true = (1+t*k*j)/4 := by
  norm_num [density,wt]
  ring

theorem weight_pos (t k j : ℝ) (ht : |t| < 1) (hk : |k|=1) (hj : |j|=1) :
    0 < wt t k j := by
  have a : |t*k*j| < 1 := by rwa [abs_mul,abs_mul,hk,hj,mul_one,mul_one]
  unfold wt
  linarith [(abs_lt.mp a).1]

theorem positive_block (c b t k j : ℝ) (hw : 0 < wt t k j)
    (hj : j^2=1) (h : c^2+b^2<1) :
    0 < density c b t k j false false ∧
    0 < density c b t k j false false * density c b t k j true true -
      density c b t k j false true * density c b t k j true false := by
  have a : 0 < 1+c := by nlinarith [sq_nonneg b]
  have e : 0 < 1-(c^2+b^2) := by linarith
  norm_num [density]
  constructor
  · exact mul_pos hw a
  · have d := mul_pos (sq_pos_of_pos hw) e
    apply sub_pos.mp
    apply lt_of_lt_of_eq d
    ring_nf
    rw [hj]
    ring

/-- Output Z expectation in k block, coherences in marker
    removed by the trace and rotation cosines x and y. -/
def block (c b t k x y : ℝ) :=
  (density c b t k 1 false false - density c b t k (-1) false false)*x +
  (density c b t k 1 true true - density c b t k (-1) true true)*y

theorem single_blind (c b t x y : ℝ) :
    block c b t 1 x y + block c b t (-1) x y = 0 := by
  norm_num [block,density,wt]
  ring

theorem joint_signal (c b t x y : ℝ) :
    block c b t 1 x y - block c b t (-1) x y -
    (block 0 b t 1 x y - block 0 b t (-1) x y) = c*t*(x-y)/2 := by
  norm_num [block,density,wt]
  ring

/-- A second, independent source with spectator and marker
    uncorrelated. j,k,i are memory, spectator and marker signs. -/
def second (r c j k i : ℝ) := (1+r*k*j+c*i*j)/8

theorem independent (r c k i : ℝ) :
    second r c 1 k i + second r c (-1) k i = 1/4 := by
  unfold second
  ring

theorem unread (r c j k i : ℝ) :
    (second r c j k i + second r c j k (-i))/2 = second r 0 j k i := by
  unfold second
  ring

def report (r c k x y : ℝ) :=
  (second r c 1 k 1 - second r c (-1) k 1)*x +
  (second r c 1 k (-1) - second r c (-1) k (-1))*y

theorem both_scores (r c x y : ℝ) :
    report r c 1 x y - report r c (-1) x y = r*(x+y)/2 ∧
    report r c 1 x y + report r c (-1) x y = c*(x-y)/2 := by
  unfold report second
  constructor <;> ring

#print axioms trace_spectator
#print axioms pinching
#print axioms memory
#print axioms weight_pos
#print axioms positive_block
#print axioms single_blind
#print axioms joint_signal
#print axioms independent
#print axioms unread
#print axioms both_scores
end OldBit
