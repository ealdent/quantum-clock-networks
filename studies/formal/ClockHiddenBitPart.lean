import Formal.ClockHiddenBitPhases

/-!
An energy component of w has energy t and leaves a remainder
in the range of H−t. This definition accounts for the full
degenerate eigenspace without selecting a basis.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.HiddenBit
open Readout Resonance Register Offset Apparatus Grouped

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]
variable {H P : Operator X}
variable {t r : ℝ} {u v w : X → ℂ}

open Selection
def Part (H : Operator X) (t : ℝ) (w v : X → ℂ) :=
  Eigen H t v ∧ ∃ z, H z - (t:ℂ) • z = w-v

theorem separated (s : SymmetricOp H) (e : Eigen H t v) (z : X → ℂ) :
    dot v (H z - (t:ℂ) • z) = 0 := by
  rw [dot_sub_r,s,e,dot_scale_l,dot_scale_r,Complex.conj_ofReal,sub_self]

theorem orthogonal (s : SymmetricOp H) (e : Part H t w v) {M : Operator X}
    (p : Commute H M) :
    dot v (M (w-v)) = 0 ∧ dot (w-v) (M v) = 0 := by
  obtain ⟨g,z,h⟩ := e
  rw [← h,map_sub,map_smul,← commute_apply _ _ p,separated s g,← dual]
  have j : Eigen H t (M v) := by
    rw [Eigen,commute_apply _ _ p,g,map_smul]
  simp only [separated s j,map_zero,and_self]

def turn (w v : X → ℂ) (a : ℂ) := w + (a-1) • v

omit [Fintype X] in
theorem next_part (p : Part H t w v) (q : Part H r w u) (g : t ≠ r) (a : ℂ) :
    Part H r (turn w v a) u := by
  let b := (a-1)/((t:ℂ)-r)
  have d : b*((t:ℂ)-r) = a-1 := div_mul_cancel₀ _ (sub_ne_zero.mpr (by exact_mod_cast g))
  obtain ⟨e,z,h⟩ := q
  refine ⟨e,z + b • v,?_⟩
  rw [map_add,map_smul,p.1,smul_add,smul_smul,smul_smul,mul_comm (r:ℂ)]
  unfold turn
  rw [← d,mul_sub,sub_smul,← sub_add_sub_comm,h]
  abel

end ClockNetwork.HiddenBit
