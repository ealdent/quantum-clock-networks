import SplitRepeatDefect

/-! # Recovering the actual ADM translation on the point-split grid -/
noncomputable section
namespace ADM.Split.Repeat
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM
open SplitWick.Wave.Cube (scale frame Frequency side)
variable {n : ℕ}

def e0 : Vec R := fun i => if i = 0 then 1 else 0
def forward (n : ℕ) := rot n (eight.steps n) + rot n (arm 0 r1 n)
def back (n : ℕ) := rot n (eight.steps n) + rot n (-arm 0 r1 n)
def gain (n : ℕ) := (2 * mesh n)⁻¹

theorem deriv_e0 (i k : I) : chart.d i (e0 k) = 0 := by
  by_cases h : k = 0 <;> simp [e0,h]

theorem read_mul (x : Raw n) (s : Cell n) (e f : E) :
    read x s (.mul e f) = read x s e * read x s f := rfl

theorem read_add (x : Raw n) (s : Cell n) (e f : E) :
    read x s (.add e f) = read x s e + read x s f := rfl

theorem read_coeff (x : Raw n) (s : Cell n) (f : R) :
    read x s (.coeff f) = eval (node n s) f := rfl

theorem read_move (x : Raw n) (s : Cell n) (a : Near) (e : E) :
    read x s (.step (.move a) e) = read x (s + rot n (a.steps n)) e := rfl

theorem read_letter (x : Raw n) (s : Cell n) (u : Slot × Bool) :
    read x s (.field u) = x (s,u) := rfl

theorem read_stencil (x : Raw n) (s : Cell n) (i j : I) :
    read x s (movedD 0 i j) = gain n * ((axisBlock (s + forward n) false i j).eval x -
      (axisBlock (s + back n) false i j).eval x) := by
  have h : r1.h n = mesh n := by simp [r1, Radius.fixed, Radius.h]
  simp only [movedD,symField,read_mul,read_half,read_add,read_move,read_diff,read_letter,
    axis_eval,forward,back,add_assoc,h,gain]
  ring

theorem read_translation (x : Raw n) (s : Cell n) :
    read x s (SplitADM.shift e0) =
      ∑ i, ∑ j, (axisBlock s true i j).eval x * (gain n *
        ((axisBlock (s + forward n) false i j).eval x -
          (axisBlock (s + back n) false i j).eval x)) := by
  have ev (k : I) : eval (node n s) (e0 k) = if k=0 then 1 else 0 := by
    by_cases h : k = 0 <;> simp [e0,h]
  simp only [SplitADM.shift,pairE,read_total,read_mul,read_add,read_coeff,deriv_e0,map_zero,
    mul_zero,add_zero,ev,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,↓reduceIte,
    read_stencil,read_p,axis_eval,momentumAt]

#print axioms deriv_e0
#print axioms read_stencil
#print axioms read_translation

end ADM.Split.Repeat
