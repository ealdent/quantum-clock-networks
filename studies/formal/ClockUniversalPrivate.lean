import Formal.ClockUniversalPort

/-!
When a flag is off, the corresponding setting can
be varied without altering the bank state or pointer.
This gives an invariant cell subspace for every pin.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Universal
open Readout Resonance Register Offset

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

variable (A B : Family (ZMod d) X) (i : Bool) (x y : ZMod d) (l : Flags)

omit [NeZero d] in
theorem arranged (b a : ZMod d) :
    arrange i b a = arrange i x y ↔ b=x ∧ a=y := by
  cases i <;> simp [arrange,and_comm]

theorem private_cell (m : Flags) (b : ZMod d) (k : Device d X) :
    port (cell A B (arrange i x y) l) i m b k =
      if b=y ∧ m=l then answer A B (arrange i x y) l k • Meter.ket x else 0 := by
  funext z
  by_cases h : b=y ∧ m=l
  · rcases h with ⟨rfl,rfl⟩
    simp [port,cell,arranged,Pi.smul_apply,Meter.ket,eq_comm]
  simp [port,cell,arranged,h,and_assoc]

theorem wire_cell (φ : Source d) (h : weight φ = 1) :
    sourceTerm i φ (cell A B (arrange i x y) l) =
      if Offset.ready i l then
        ∑ z, ((Offset.pin φ) (Meter.ket x) z) • cell A B (arrange i z y) l else 0 := by
  rw [wire_action φ h]
  funext t
  obtain ⟨⟨m,b,k,r⟩,rfl⟩ := (wires i).surjective t
  rw [Equiv.symm_apply_apply]
  change (if Offset.ready i m then
    (Offset.pin φ) (port (cell A B (arrange i x y) l) i m b k) r else 0) =
    (if Offset.ready i l then
      ∑ z, ((Offset.pin φ) (Meter.ket x) z) • cell A B (arrange i z y) l else 0) (arrange i r b,m,k)
  rw [private_cell]
  by_cases u : b=y ∧ m=l
  · rcases u with ⟨rfl,rfl⟩
    by_cases a : Offset.ready i m
    · simp [a,sum_apply,Pi.smul_apply,cell,arranged,local_ready A B i m b _ a,mul_comm]
    simp [a]
  by_cases a : Offset.ready i l <;> simp [a,u,sum_apply,Pi.smul_apply,cell,arranged,and_assoc]

end ClockNetwork.Universal
