import Formal.ClockHiddenBitPart

/-!
Changing one complete energy component by a unit phase preserves
the expectation of every commuting operator, including the identity.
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
open scoped ComplexConjugate
def Same (H : Operator X) (u w : X → ℂ) :=
  ∀ M : Operator X, Commute H M → dot u (M u) = dot w (M w)

theorem Same.norm (h : Same H u w) : weight u = weight w := by
  have a := h 1 (Commute.one_right H)
  rwa [Module.End.one_apply,Module.End.one_apply,dot_self,dot_self,
    Complex.ofReal_inj] at a

theorem unchanged (s : SymmetricOp H) (p : Part H t w v) (a : ℂ)
    (h : Complex.normSq a = 1) : Same H w (turn w v a) := by
  intro M c
  obtain ⟨l,r⟩ := orthogonal s p c
  have x (b : ℂ) (e : Complex.normSq b = 1) :
      dot (turn w v b) (M (turn w v b)) =
      dot (w-v) (M (w-v)) + dot v (M v) := by
    have z : b*conj b = 1 := by rw [Complex.mul_conj,e,Complex.ofReal_one]
    rw [show turn w v b = w-v + b • v by unfold turn;rw [sub_smul,one_smul];abel]
    rw [map_add,map_smul,Universal.dot_plus,dot_add_r,dot_add_r,dot_scale_r,r,
      dot_scale_l,l,dot_scale_r,dot_scale_l,← mul_assoc,z]
    ring
  have y := x 1 (by simp)
  simp only [turn,sub_self,zero_smul,add_zero] at y
  exact y.trans (x a h).symm

theorem together (s : SymmetricOp H) (p : Part H t w v) (q : Part H r w u) (g : t ≠ r)
    {a b : ℂ} (h : Complex.normSq a = 1) (j : Complex.normSq b = 1) :
    Same H w (turn (turn w v a) u b) :=
  fun M c => (unchanged s p a h M c).trans (unchanged s (next_part p q g a) b j M c)

end ClockNetwork.HiddenBit
