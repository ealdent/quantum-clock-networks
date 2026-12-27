import Formal.ClockEventSigns

/-!
Interfere two inputs in a fixed row. The other
responses cancel against a uniform vector on that row.
This bounds every binary contrast with no assumption
of a diagonal readout.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Event
open Readout Resonance Register Offset Universal Tolerance

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

variable (d2 : 2 ≤ d) (L : Model d X Y) (T : Operator (Space d X × Y))
variable (r : Y → ℂ) (h : weight r = 1) (ε : ℝ) (b : 0 ≤ ε) (m : usable L T ε)
variable (x z y : ZMod d) (k : x ≠ z)

theorem on_strip (f : Choice d → ℝ) (i j : ZMod d) :
    amount L f (i,y) (j,y) = Tolerance.gain L * (f (j,y)-f (i,y)) := by
  by_cases g : j=i
  · simp [g,amount]
  simp [amount,adjacent,g]

theorem difference (f : Choice d → ℝ) :
    (∑ q, strip y q * ∑ w, swing (x,y) (z,y) w * amount L f q w) =
      L.a * (f (x,y) - f (z,y)) := by
  rw [strip_sum]
  simp only [swing_sum,on_strip,← mul_sub,sub_sub_sub_cancel_right,sum_const,card_univ,
    ZMod.card,nsmul_eq_mul,Tolerance.gain]
  have p : (d:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  field_simp

def contrast (p q : Choice d) := |outcome L T r p - outcome L T r q|
def ceiling := min 1 (Real.sqrt (2*d) * ε / |L.a|)

include d2 m h k b in
theorem ceiling_bound : contrast L T r (x,y) (z,y) ≤ ceiling L ε := by
  have v : (x,y) ≠ (z,y) := fun e => k (congrArg Prod.fst e)
  have g := bilinear d2 L T r h ε m (strip y) (swing (x,y) (z,y))
  rw [difference,strip_sq,swing_sq _ _ v] at g
  have a := range_of L r T m.1 h (x,y)
  have w := range_of L r T m.1 h (z,y)
  rw [contrast,ceiling,le_min_iff]
  refine ⟨abs_le.mpr ⟨by linarith [a.1,w.2],by linarith [a.2,w.1]⟩,?_⟩
  rw [le_div_iff₀ (abs_pos.mpr L.active)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_abs,sq_abs,mul_pow,Real.sq_sqrt (by positivity)]
  rw [mul_pow] at g
  linear_combination g

end ClockNetwork.Event
