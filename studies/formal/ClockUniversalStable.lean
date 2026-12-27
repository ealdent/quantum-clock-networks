import Formal.ClockUniversalError

/-!
For uniform amplitudes every single-coordinate change
has link magnitude 1/d. Join any two dial pairs with
two such changes to bound a binary probability contrast.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Universal
open Readout Resonance Register Offset

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Apparatus Witness
variable (d2 : 2 ≤ d) (L : Model d X Y) (T : Operator (Space d X × Y))
variable (t : Sharp L T) (e : Effect T) (φ ψ : Source d)
variable (h : weight φ = 1) (k : weight ψ = 1)
variable (r : Y → ℂ) (hr : weight r = 1) (ε : ℝ) (b : 0 ≤ ε)

omit [NeZero d] in
theorem flat_size (i : Bool) (x z y : ZMod d) (g : x ≠ z) :
    ‖link true (arrange i x y) (arrange i z y) (Offset.flat d) +
      link false (arrange i x y) (arrange i z y) (Offset.flat d)‖ = 1/(d:ℝ) := by
  cases i <;> simp [link,arrange,dialAt,g,Offset.flat,amp_real,amp_norm]

variable (f : Witness.BoundedBy (defect L T (Offset.flat d) (Offset.flat d)) (ε^2))
include d2 t e hr b f
theorem one_step (i : Bool) (x z y : ZMod d) :
    |outcome L T r (arrange i x y) - outcome L T r (arrange i z y)| ≤ d*ε/|L.a| := by
  have p : 0 < (d:ℝ) := by exact_mod_cast NeZero.pos d
  have u : 0 < |L.a| := abs_pos.mpr L.active
  by_cases g : x=z
  · rw [g,sub_self,abs_zero]
    positivity
  have w := weighted_contrast d2 L T t e _ _ flat_unit flat_unit r hr ε b f
    (arrange i x y) (arrange i z y)
  rw [flat_size i x z y g,mul_one_div,div_mul_eq_mul_div,(div_le_iff₀ p)] at w
  rw [le_div_iff₀ u,mul_comm _ |L.a|,mul_comm (d:ℝ)]
  exact w

theorem stable (p q : Choice d) :
    |outcome L T r p - outcome L T r q| ≤ 2*d*ε/|L.a| := by
  have w := one_step d2 L T t e r hr ε b f true p.1 q.1 p.2
  have v := one_step d2 L T t e r hr ε b f false p.2 q.2 q.1
  exact (abs_sub_le _ (outcome L T r (q.1,p.2)) _).trans <|
    (add_le_add w v).trans (le_of_eq (by ring))

end ClockNetwork.Universal
