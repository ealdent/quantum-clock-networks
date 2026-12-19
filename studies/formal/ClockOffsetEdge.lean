import Formal.ClockOffsetProfile

/-!
A squared norm on an oriented edge pays for a signed
linear combination of masses at its endpoints. Equality
requires transport in the ratio b/a of the mode.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

variable {D R : Type} [Fintype D] [Fintype R]

open Selection

theorem edge_identity (u v : D → ℂ) (a b : ℝ) :
    weight ((a:ℂ) • v - (b:ℂ) • u) =
      a*b*weight (v-u) - (a*b - b^2)*weight u - (a*b - a^2)*weight v := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_pow,← dot_self,
    dot_sub_l,dot_sub_r,dot_scale_l,dot_scale_r,Complex.conj_ofReal]
  ring

theorem edge (U : Operator D) (h : Isometric U) (u v : D → ℂ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    (1-b/a)*weight u + (1-a/b)*weight v ≤ weight (v-U u) := by
  have w := weight_nn ((a:ℂ) • v - (b:ℂ) • U u)
  rw [edge_identity,h u] at w
  field_simp
  linarith

end ClockNetwork.Offset
