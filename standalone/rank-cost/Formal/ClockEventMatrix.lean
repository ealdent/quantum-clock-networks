import Formal.ClockEventAny

/-!
Test the actual joint commutator on coherent sums of
start columns. Its real compression is the weighted
difference matrix even on the diagonal.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Event
open Readout Resonance Register Offset Universal Tolerance

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Selection
open scoped ComplexConjugate
variable (d2 : 2 ≤ d) (L : Model d X Y) (T : Operator (Space d X × Y))
variable (r : Y → ℂ) (h : weight r = 1) (ε : ℝ) (b : 0 ≤ ε) (m : usable L T ε)

theorem diagonal (e : Apparatus.Effect T) (v : Space d X × Y → ℂ) :
    (dot v (Tolerance.residual L T v)).re = 0 := by
  let J := jointLaw L (Offset.flat d) (Offset.flat d)
  change (dot v (T (J v) - J (T v))).re = _
  rw [dot_sub_r,e.herm,show dot v (J (T v)) = _ from law_herm L _ _ v _,
    ← dual,Complex.sub_re,Complex.conj_re,sub_self]

include d2 m in
theorem real_entry (q w : Choice d) :
    (dot (col L q start r) (Tolerance.residual L T (col L w start r))).re =
      amount L (outcome L T r) q w := by
  by_cases k : q=w
  · rw [k,diagonal L T m.1]
    simp [amount]
  rw [element d2 L T m.2.1 m.1 r _ _ k,Complex.ofReal_re]

def send (v : Choice d → ℝ) :=
  expand (fun q => col L q start r) (fun q => (v q:ℂ))

include h in
theorem send_mass (v : Choice d → ℝ) :
    weight (send L r v) = ∑ q, (v q)^2 := by
  have a := (cells L r h).coordinates (fun q => (v q:ℂ)) (fun q => (v q:ℂ))
  rw [dot_self,dot_self,Complex.ofReal_inj] at a
  refine a.trans ?_
  simp only [weight,Complex.normSq_ofReal,sq]

include d2 m in
theorem projected (v : Choice d → ℝ) (q : Choice d) :
    (dot (col L q start r) (Tolerance.residual L T (send L r v))).re =
    ∑ w, v w * amount L (outcome L T r) q w := by
  have g : Tolerance.residual L T (send L r v) =
      expand (fun w => Tolerance.residual L T (col L w start r)) (fun w => (v w:ℂ)) := by
    simp only [send,expand_eq,map_sum,map_smul]
  rw [g,right_sum,Complex.re_sum]
  simp only [Complex.re_ofReal_mul,real_entry d2 L T r ε m]

include d2 m h in
theorem bilinear (u v : Choice d → ℝ) :
    (∑ q, u q * ∑ w, v w * amount L (outcome L T r) q w)^2 ≤
      (∑ q, (u q)^2) * (ε^2 * ∑ w, (v w)^2) := by
  have a := (Apparatus.re_sq (send L r u) (Tolerance.residual L T (send L r v))).trans
    (mul_le_mul_of_nonneg_left (m.2.2 (send L r v)) (weight_nn _))
  rw [send_mass L r h,send_mass L r h] at a
  rw [show send L r u = expand (fun q => col L q start r)
    (fun q => (u q:ℂ)) from rfl,left_sum,Complex.re_sum] at a
  simpa only [Complex.conj_ofReal,Complex.re_ofReal_mul,projected d2 L T r ε m] using a

end ClockNetwork.Event
