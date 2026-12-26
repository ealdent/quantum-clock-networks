import Formal.ClockUniversalLink

/-!
Insert a private source term between two distinct initial
cells of a sharp-compatible detector. All but one summand
vanish. The surviving factor acts only on the reference.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Universal
open Readout Resonance Register Offset

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Apparatus Selection Witness
variable (d2 : 2 ≤ d) (L : Model d X Y) (T : Operator (Space d X × Y)) (t : Sharp L T)
variable (i : Bool) (p q : Choice d) (φ : Source d) (r s : Y → ℂ)

theorem initial_action (h : weight φ = 1) :
    joined (sourceTerm i φ) 0 (col L q start s) =
      ∑ z, pin φ (Meter.ket (dialAt i q)) z • col L (arrange i z (dialAt (!i) q)) start s := by
  have v := wire_cell L.A L.B i (dialAt i q) (dialAt (!i) q) start φ h
  rw [at_both,if_pos (by cases i <;> rfl)] at v
  rw [col,tensor_left,v]
  let V := tensor (Space d X) s
  change V _ = _
  rw [map_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [map_smul]
  rfl

include d2 t in
theorem off_amplitude (w : p ≠ q) (h : weight φ = 1) :
    dot (col L p start r) (T (joined (sourceTerm i φ) 0 (col L q start s))) =
      link i p q φ * dot r (response L T p s) := by
  rw [initial_action L i q φ s h,map_sum,dot]
  simp only [sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,mul_sum]
  rw [sum_comm]
  have f (z : ZMod d) :
      (∑ j, (starRingEnd ℂ) (col L p start r j) * (pin φ (Meter.ket (dialAt i q)) z *
        T (col L (arrange i z (dialAt (!i) q)) start s) j)) =
      pin φ (Meter.ket (dialAt i q)) z *
        entry L T p (arrange i z (dialAt (!i) q)) start start r s := by
    rw [entry,dot,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm ..
  simp only [f,classification L T d2 t,pair_cell,contributes]
  by_cases b : dialAt (!i) p=dialAt (!i) q
  · simp [b,valid,Offset.start,mul_ite,ite_mul,pin_mixing i p q φ w b]
  simp [b,link]

end ClockNetwork.Universal
