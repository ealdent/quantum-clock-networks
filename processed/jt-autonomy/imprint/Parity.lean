import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/- A rail is one of the two rays. The two bits specify which ray
   carries each of two excitations. The coherent mixture is diagonal
   in a joint parity basis; below we verify the physical matrix. -/
noncomputable section
namespace Rail
abbrev Idx := Bool × Bool
def flip (x : Idx) : Idx := (!x.1, x.2)
def both (x : Idx) : Idx := (!x.1, !x.2)
def same (x : Idx) : ℝ := if x.1 = x.2 then 1 else -1
def pop (x : Idx) : ℝ := (if x.1 then 1 else 0) + (if x.2 then 1 else 0)
def m (c b : ℝ) (x y : Idx) :=
  (1 + c*same x)/4 * ((if x=y then (1:ℝ) else 0) +
    (if both x=y then b else 0))

theorem geometric (x : Idx) :
    (pop x - 1)^2 = (1+same x)/2 ∧
    pop x + pop (both x) = 2 := by
  rcases x with ⟨_|_,_|_⟩ <;> norm_num [pop,both,same]

theorem orientation (c b : ℝ) (x y : Idx) : m c b (both x) (both y) = m c b x y := by
  rcases x with ⟨_|_,_|_⟩ <;> rcases y with ⟨_|_,_|_⟩ <;> rfl

theorem marginal (c b : ℝ) (i j : Bool) :
    m c b (false,i) (false,j) + m c b (true,i) (true,j) =
      if i=j then 1/2 else 0 := by
  cases i <;> cases j <;> norm_num [m,both,same] <;> ring

/-- Nonselective projection of the exchange phase. -/
theorem dephase (c b : ℝ) (x y : Idx) :
    (m c b x y + m c b (flip x) (flip y))/2 = m 0 b x y := by
  rcases x with ⟨_|_,_|_⟩ <;> rcases y with ⟨_|_,_|_⟩ <;>
    norm_num [m,both,flip,same] <;> ring

/-- Tested against an arbitrary column. The bilinear identity gives
    Bell eigenvalues (1 + c*s)(1 + b*t)/4 in sectors s,t = ±1. -/
theorem eigen (c b : ℝ) (x y : Idx) (t : ℝ) (ht : t^2=1) :
    m c b x y + t*m c b (both x) y =
    (1 + c*same x)*(1+b*t)/4 *
       ((if x=y then (1:ℝ) else 0) + (if both x=y then t else 0)) := by
  rcases x with ⟨_|_,_|_⟩ <;> rcases y with ⟨_|_,_|_⟩ <;>
    norm_num [m,both,same] <;> ring_nf <;> rw [ht] <;> ring

theorem positive (c b s t : ℝ) (hc : |c| < 1) (hb : |b| < 1)
    (hs : |s| = 1) (ht : |t| = 1) :
    0 < (1+c*s)*(1+b*t)/4 := by
  have a : |c*s| < 1 := by rwa [abs_mul,hs,mul_one]
  have z : |b*t| < 1 := by rwa [abs_mul,ht,mul_one]
  apply div_pos (mul_pos _ _) (by norm_num)
  · linarith [(abs_lt.mp a).1]
  · linarith [(abs_lt.mp z).1]

def yes (c b : ℝ) :=
  m c b (false,false) (false,false) + m c b (true,true) (true,true)
theorem score (c b : ℝ) : (yes c b + 1-yes 0 b)/2 = 1/2+c/4 := by
  norm_num [yes,m,both,same]
  ring

/-- A clock that only couples to the total population cannot see
    this signal. Both hypotheses have the same total exactly. -/
theorem blind_total (f : ℝ → ℝ) (x : Idx) :
    f (pop x + pop (both x)) = f (pop (flip x) + pop (both (flip x))) := by
  rw [(geometric x).2,(geometric (flip x)).2]

#print axioms geometric
#print axioms orientation
#print axioms marginal
#print axioms dephase
#print axioms eigen
#print axioms positive
#print axioms score
#print axioms blind_total
end Rail
