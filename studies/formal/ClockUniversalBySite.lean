import Formal.ClockUniversalSupport

/-!
A reference action controlled by system coordinates
commutes with a system operator if it is constant across
every nonzero entry of that operator.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Universal
open Readout Resonance Register Offset

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Witness Apparatus
variable (H : Operator X) (Q : X → Operator Y)
theorem by_site (h : ∀ x y, H (Meter.ket y) x ≠ 0 → Q x = Q y) :
    Commute (joined H 0) (byLabel (Equiv.refl _) Q) := by
  apply LinearMap.ext
  intro u
  funext z
  rcases z with ⟨x,y⟩
  rw [Module.End.mul_apply,Module.End.mul_apply,left_op]
  change H (fun t => Q t (fun j => u (t,j)) y) x =
    Q x (fun j => joined H 0 u (x,j)) y
  simp only [left_op]
  rw [← interchange H (Q x) (fun t j => u (t,j)),Offset.entries,Offset.entries H]
  refine sum_congr rfl fun j _ => ?_
  by_cases g : H (Meter.ket j) x = 0
  · simp [g]
  rw [h x j g]

variable (i : Bool) (φ : Source d) (h : weight φ = 1)
variable (Q : Choice d → Operator Y) (e : respects i φ Q)
include h e
omit [Fintype Y] in
theorem neighbors (a b : Space d X) (w : sourceTerm i φ (Meter.ket b) a ≠ 0) :
    Q a.1 = Q b.1 := by
  by_cases g : a=b
  · rw [g]
  obtain ⟨⟨l,y,j,x⟩,rfl⟩ := (wires i).surjective a
  rw [wire_action φ h] at w
  simp only [Equiv.symm_apply_apply,localTests,LinearMap.coe_mk,AddHom.coe_mk] at w
  change Q (arrange i x y) = Q b.1
  by_cases f : Offset.ready i l
  · rw [if_pos f,Offset.pin,LinearMap.sub_apply,Module.End.one_apply,Selection.outer_apply,
      Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at w
    have n : b ≠ (arrange i x y,l,j) := Ne.symm g
    have z : port (Meter.ket b) i l y j x = 0 := if_neg n
    rw [z,zero_sub,neg_ne_zero] at w
    obtain ⟨m,t⟩ := mul_ne_zero_iff.mp w
    obtain ⟨v,_,nz⟩ := exists_ne_zero_of_sum_ne_zero m
    obtain ⟨v1,v2⟩ := mul_ne_zero_iff.mp nz
    have u : b = (arrange i v y,l,j) := by
      by_contra bad
      exact v2 (if_neg bad)
    rw [u]
    exact e x v t (by simpa using v1) y
  simp [f] at w

end ClockNetwork.Universal
