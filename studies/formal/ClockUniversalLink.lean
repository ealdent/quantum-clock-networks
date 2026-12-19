import Formal.ClockUniversalBlind

/-!
A general source vector links every two values in its
support. The other dial must agree. Compute the relevant
off-diagonal amplitude before taking a commutator.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Universal
open Readout Resonance Register Offset

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Apparatus Selection Witness
open scoped ComplexConjugate
variable (i : Bool) (p q : Choice d) (φ : Source d)
def link : ℂ :=
  if dialAt (!i) p=dialAt (!i) q then -(φ (dialAt i p) * conj (φ (dialAt i q))) else 0

omit [NeZero d] in
theorem reverse_link : conj (link i p q φ) = link i q p φ := by
  by_cases h : dialAt (!i) p = dialAt (!i) q
  · simp [link,h,mul_comm]
  simp [link,h,Ne.symm h]

omit [NeZero d] in
theorem unequal (h : p ≠ q) (b : dialAt (!i) p = dialAt (!i) q) :
    dialAt i p ≠ dialAt i q :=
  fun w => h (by cases i;exact Prod.ext b w;exact Prod.ext w b)

omit [NeZero d] in
theorem contributes (z : ZMod d) :
    p = arrange i z (dialAt (!i) q) ↔
      dialAt i p=z ∧ dialAt (!i) p=dialAt (!i) q := by
  cases i <;> simp [dialAt,arrange,Prod.ext_iff,and_comm]

theorem pin_mixing (w : p ≠ q) (b : dialAt (!i) p = dialAt (!i) q) :
    pin φ (Meter.ket (dialAt i q)) (dialAt i p) = link i p q φ := by
  rw [Offset.pin,LinearMap.sub_apply,Module.End.one_apply,outer_apply,
    ← dual (Meter.ket _) φ,Flag.basis_dot]
  simp [link,b,Meter.ket,Ne.symm (unequal i p q w b),mul_comm]

end ClockNetwork.Universal
