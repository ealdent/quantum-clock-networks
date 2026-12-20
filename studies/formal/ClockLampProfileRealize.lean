import Formal.ClockLampProfileCalendar

/-!
Transfer the advantage of any reference schedule to new
chronological bins. All requested signed differences are exact.
The full-label advantage can remain arbitrarily close to its
original value.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampProfile
open Readout Resonance Register Offset Apparatus Grouped

open LampOrder LampOrbit LampLimit LampCut FiniteDial Spectrum Storage
variable {I J A Y : Type} [Fintype I] [Fintype J] [Fintype A] [Fintype Y]
variable {a d z ε : ℝ} {n : ℕ}
open Stationary LampFrame
variable {X : Type} [Fintype X] {F K P : Operator X} {b : ℝ}
variable (B : Bands K levels) (W : HiddenBit.Twins F K P b)
variable (R : Rule levels a A)

theorem slack {p q : ℝ} (h : 0 ≤ q) (j : q < p) :
    ∃ ε : ℝ, 0 < ε ∧ q < budget ε p := by
  let ε := (p-q)/(2*(2+1491*q))
  have s : 0 < ε := div_pos (sub_pos.mpr j) (by positivity)
  have t : 2*(2+1491*q)*ε = p-q := mul_div_cancel₀ _ (by positivity)
  refine ⟨ε,s,?_⟩
  rw [budget,LampOrbit.share,div_mul_eq_mul_div,lt_div_iff₀ (by positivity)]
  linarith only [t,j]

theorem deliver (s : SymmetricOp K) (p : Sharp P) (h : a ≠ 0) (z : ℝ) (e : 0 ≤ d)
    {v : Fin (n+1) → ℝ} (b' : ∑ j, v j = 0) {q : ℝ} (c : amount v ≤ q)
    (l : q < amount (LampCut.delta B W R)) :
    ∃ (Y : Type) (_ : Fintype Y) (D : Rule levels a Y) (g : Y → Fin (n+1)),
      Separated D g z d ∧ collect g (LampCut.delta B W D) = v ∧
      q < amount (LampCut.delta B W D) := by
  obtain ⟨ε,m,k⟩ := slack ((nonnegative v).trans c) l
  obtain ⟨t,w,f,o⟩ := places R n z e m
  have r := capacity B W R s p w m
  obtain ⟨L,M,u⟩ := allocate 0 b' (c.trans_lt k) (fun j => (r j).1) (fun j => (r j).2)
  obtain ⟨Y,y,D,x,i⟩ := calendar B W R h w m f o L M
  exact ⟨_,_,D,bin 0,x,realize _ _ _ _ _ _ i 0 (blind B W s D) b' u,
    k.trans_le (retain _ _ _ _ _ _ i r)⟩

end ClockNetwork.LampProfile
