import Formal.ClockWallCoordinates
import Formal.ClockRadialField

/-!
A state with one defect has an equivalent description by q complex
program waves. No restriction on the rows or on the amplitudes is made.
All sums below are identities on the unrestricted space.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Wall
open Token Circle Program Readout

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

variable {B : Type}

def site (a : Paint n q) : ZMod n := if h : Single a then h.choose else 0
def index (a : Paint n q) : Index n q := (site a,a (site a))

def sheet (u : Wave n q B) (c : ZMod q) : Program.Wave (graph n) B := fun p a => u p (put c a)

def assemble (v : ZMod q → Program.Wave (graph n) B) : Wave n q B := fun p z =>
  if Single z.1 then v (index z.1).2 p ((index z.1).1,z.2) else 0

omit [NeZero q] in
theorem reconstruct {a : Paint n q} (s : Single a) :
    texture (index a).1 (index a).2 = a := by
  have k : walls a = {site a} := by rw [site,dif_pos s]; exact s.choose_spec
  exact (recover a _ fun j h => by rw [← mem_walls,k,mem_singleton]; exact h).symm

variable (e : (n:ZMod q) ≠ 0)
include e

omit [NeZero q] in
theorem index_at (t : ZMod n) (c : ZMod q) :
    index (texture t c) = (t,c) :=
  texture_inj e (reconstruct ⟨t,one t c e⟩)

omit [NeZero q] in
theorem assembled (v : ZMod q → Program.Wave (graph n) B) (c : ZMod q) (p : Input n)
    (a : State (graph n) B) : assemble v p (put c a) = v c p a := by
  rw [assemble,if_pos (in_fiber e _ _)]
  simp only [put,index_at e]

omit [NeZero q] in
theorem sheets (v : ZMod q → Program.Wave (graph n) B) : sheet (assemble v) = v := by
  funext c p a; exact assembled e v c p a

variable [Fintype B]

theorem sum_inside (H : Space n q B → ℝ) :
    (∑ z, if Single z.1 then H z else 0) = ∑ r : Index n q, ∑ x, H (atIndex r x) := by
  rw [sum_one_wall e,Fintype.sum_prod_type,Fintype.sum_prod_type]
  exact sum_congr rfl fun _ _ => sum_comm

theorem sum_rows (H : Space n q B → ℝ) (k : ∀ z, ¬ Single z.1 → H z = 0) :
    ∑ z, H z = ∑ r : Index n q, ∑ x, H (atIndex r x) := by
  rw [← sum_inside e]
  exact sum_congr rfl fun z _ => by split; rfl; exact k z ‹_›

theorem inside_le (H : Space n q B → ℝ) (nn : ∀ z, 0 ≤ H z) :
    ∑ r : Index n q, ∑ x, H (atIndex r x) ≤ ∑ z, H z := by
  rw [← sum_inside e,sum_one_wall e]
  exact fiber_le e _ nn

theorem sheet_sum (H : Space n q B → ℝ) :
    (∑ z, if Single z.1 then H z else 0) =
      ∑ c : ZMod q, ∑ a : State (graph n) B, H (put c a) := by
  rw [sum_one_wall e,sum_comm]

theorem assemble_mass (v : ZMod q → Program.Wave (graph n) B) :
    mass (assemble v) = ∑ c, Program.norm (v c) := by
  rw [mass]
  conv_rhs => unfold Program.norm; rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [weight,sum_fibers e]
  have h (z : Space n q B) : (if Single z.1 then 0 else Complex.normSq (assemble v p z)) = 0 := by
    by_cases k : Single z.1 <;> simp [assemble,k]
  simp only [h,sum_const_zero,add_zero,assembled e]
  rw [sum_comm]
  rfl

end ClockNetwork.Wall
