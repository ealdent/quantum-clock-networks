import Formal.ClockTwinEnergy

/-!
Partial trace on the original product basis. Fix the wall reading
of the first ring and sum over all its other coordinates. Compute
every matrix element of the conditional wave on the second ring.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Resonance
open Token Circle

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

open scoped ComplexConjugate Real

def block (t : ZMod n) (w : Twin (Basis n q)) : Twin (Basis n q) :=
  fun y z => reduced t (fun x => w x z) (fun x => w x y)

def projector {X : Type} (g h : X → ℂ) : Twin X := fun y z => g y * conj (h z)

def state {X : Type} (g h : X → ℂ) (u : ℂ) : Twin X := fun y z =>
  (projector g g y z + projector h h y z +
   u * projector g h y z + conj u * projector h g y z)/2

def relative (b : Bool) (t : ZMod n) := (amplitude n:ℂ)*phase b t
def conditioned (b : Bool) (q : ℕ) (t : ZMod n) :=
  state (rest n q) (travel b n q) (relative b t)

variable (t : ZMod n)
theorem expansion (g h : Wave n q) (y z : Basis n q) :
    block t (share g h) y z =
      (reduced t g g * projector h h y z + reduced t h h * projector g g y z +
      reduced t g h * projector g h y z + reduced t h g * projector h g y z)/2 := by
  simp only [block,reduced,projector,sum_mul,← sum_add_distrib,sum_div]
  refine sum_congr rfl fun x _ => ?_
  by_cases d : located t x
  · simp only [if_pos d,share,map_add,map_mul]
    linear_combination (conj (g x)*conj (h z)+conj (h x)*conj (g z)) *
      (g x*h y+h x*g y) * half_norm
  simp [d]

variable (b : Bool) (e : (n:ZMod q) ≠ 0)
include e

theorem density (y z : Basis n q) :
    block t (joint b n q) y z = conditioned b q t y z / n := by
  rw [joint,expansion,reverse_entry t (rest n q) (travel b n q),rest_at t e,travel_at b t e,
    overlap_at b t e,conditioned,state,relative,map_div₀,map_natCast]
  ring

theorem coherence (y z : Basis n q) :
    (n:ℂ)*block t (joint b n q) y z = conditioned b q t y z := by
  rw [density t b e,mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne n)]

omit e [NeZero q] in
theorem phase_law (j : ZMod n) : relative b (t+j) = relative b t * phase b j := by
  rw [relative,relative,phase_add,mul_assoc]

omit e [NeZero q] in
theorem purity_parameter : Complex.normSq (relative b t) = visibility n := by
  rw [relative,map_mul,phase_unit,mul_one,Complex.normSq_ofReal,← sq,amplitude_sq]

end ClockNetwork.Resonance
