import Formal.ClockRadialEnergy
import Formal.ClockWallStats

/-!
The nonnegative amplitudes in the reduced problem see the moduli of
the input fields. Their product probabilities agree with the original
input probabilities. The contraction pays for the entire missing norm.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Wall
open Token Circle Program Readout

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

def absolute {V : Type} (h : Program.Field V) : Program.Field V where
  amp i b := ‖h.amp i b‖
  unit i := by simpa only [Complex.normSq_ofReal,← sq,Complex.sq_norm] using
    (show ∑ b, Complex.normSq (h.amp i b) = 1 from h.unit i)

variable {B : Type} [Fintype B] (F : Board (graph n) B) (h : Program.Field (ZMod n))

omit [NeZero q] in
theorem absolute_law (P : (ZMod n → Bool) → State (graph n) B → Prop) :
    Program.prob F (absolute h) P = Program.prob F h P := by
  rw [Program.law _ _ (track n),Program.law _ h (track n)]
  simp only [init,map_prod,absolute,Complex.normSq_ofReal,← sq,Complex.sq_norm]

variable (e : (n:ZMod q) ≠ 0) (u : Wave n q B)
def radial : Program.Wave (graph n) B := fun p => reduce (u p)

omit [Fintype B] in
theorem mismatch_le (p : ZMod n → Bool) (i : ZMod n) (b : Bool) (a : State (graph n) B) :
    Complex.normSq (mismatch (absolute h) (radial u) p i b a) ≤
      ∑ c : ZMod q, Complex.normSq (checkInput h u p i b (put c a)) := by
  by_cases k : a.2 i = none
  · have z := shorter (fun c : ZMod q => h.amp i b * u p (put c a))
      (fun c => h.amp i (p i) * u (Function.update p i b) (put c a))
    rw [radius_scale,radius_scale] at z
    simpa only [mismatch,radial,absolute,reduce,checkInput,put,k,if_true,weight] using z
  simp [mismatch,checkInput,put,k]

include e

theorem field_le : fieldCost (absolute h) (radial u) ≤ field h u := by
  refine div_le_div_of_nonneg_right (sum_le_sum fun p _ => sum_le_sum fun i _ =>
    sum_le_sum fun b _ => ?_) (by norm_num)
  exact (sum_le_sum fun a _ => mismatch_le h u p i b a).trans (fiber_le e _
    (fun _ => Complex.normSq_nonneg _))

def mass (u : Wave n q B) := ∑ p, weight (u p)

theorem subnormalized : Program.norm (radial u) ≤ mass u :=
  sum_le_sum fun p _ => reduced_le e (u p)

theorem reduce_joint :
    mass u - Program.norm (radial u) + Program.energy F (absolute h) (radial u) ≤ joint F h u := by
  have a := sum_le_sum (s:=univ) fun p _ => contract (run F p) e (u p)
  rw [sum_add_distrib,sum_sub_distrib] at a
  rw [Program.energy,← add_assoc]
  exact add_le_add a (field_le h e u)

end ClockNetwork.Wall
