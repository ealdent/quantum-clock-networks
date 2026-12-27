import Formal.ClockUniversalOptimum

/-!
Keep the sharp laws exact and allow a commutation
residual at an extra setting. A single off-diagonal
entry then measures the contrast of two responses.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Universal
open Readout Resonance Register Offset

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Apparatus Selection
open scoped ComplexConjugate
variable (d2 : 2 ≤ d) (L : Model d X Y) (T : Operator (Space d X × Y))
variable (t : Sharp L T) (e : Effect T) (φ ψ : Source d)
variable (h : weight φ = 1) (k : weight ψ = 1) (p q : Choice d)
def defect := T * jointLaw L φ ψ - jointLaw L φ ψ * T

include t in
theorem residual_form (u : Space d X × Y → ℂ) :
    defect L T φ ψ u = (L.a:ℂ) •
      (T (shiftPins φ ψ u) - shiftPins φ ψ (T u)) := by
  have z := eq_add_of_sub_eq (together L φ ψ)
  rw [defect,z,LinearMap.sub_apply,Module.End.mul_apply,Module.End.mul_apply,
    LinearMap.add_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,
    map_add,map_smul,commute_apply _ _ (base L T t),smul_sub]
  abel

include t d2 e h k in
theorem residual_entry (w : p ≠ q) (r : Y → ℂ) :
    dot (col L p start r) (defect L T φ ψ (col L q start r)) =
      (L.a:ℂ) * (link true p q φ + link false p q ψ) *
        (↑(mean (response L T p) r - mean (response L T q) r) : ℂ) := by
  have g := congrArg (starRingEnd ℂ) (shift_amplitude d2 L T t φ ψ h k q p (Ne.symm w) r r)
  rw [dual,← e.herm,← shift_herm φ ψ,map_mul,map_add,
    reverse_link,reverse_link,dual,← (responds L T q e).herm] at g
  have v (x : Choice d) : (mean (response L T x) r:ℂ) = dot r (response L T x r) := by
    rw [mean,Complex.re_eq_add_conj,dual,← (responds L T x e).herm]
    ring
  rw [residual_form L T t,dot_scale_r,dot_sub_r,g,shift_amplitude d2 L T t φ ψ h k p q w,
    Complex.ofReal_sub,v,v]
  ring

end ClockNetwork.Universal
