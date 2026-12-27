import Formal.ClockWitnessAction

/-!
Projection onto equal clock readings can be taken in any
state. Its Fourier components sum the clock coefficients
on each wrapped diagonal in the energy grid.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Witness
open Readout Resonance Register

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open scoped ComplexConjugate
variable (A B : Family (ZMod d) X) (u : (X × X) × Y → ℂ)
def entries (q i : ZMod d) := extract (grid A B) u (i,i-q)

omit [Fintype Y] in
theorem both (t : ZMod d) :
    (matched A B).vec t = expand (grid A B).vec
      (fun z => amp d * four (z.1-z.2) t) := by
  funext z
  change expand A.vec (four t) z.1 * expand B.vec (four (-t)) z.2 = _
  rw [expand,expand,sum_mul,expand,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  change _ = amp d * four (i-j) t * (A.vec i z.1 * B.vec j z.2)
  rw [← four_product]; ring

omit [Fintype Y] in
theorem readback (q : ZMod d) :
    change (tags A B u) q = amp d • (∑ i, entries A B u q i) := by
  funext y
  have h (t : ZMod d) : tags A B u t y =
      ∑ z, conj (amp d * four (z.1-z.2) t) * extract (grid A B) u z y := by
    rw [tags,extract,both,left_sum];rfl
  simp only [change,expand,h,mul_sum]
  rw [sum_comm]
  have k (z : ZMod d × ZMod d) :
      ∑ t, four q t * (conj (amp d * four (z.1-z.2) t) * extract (grid A B) u z y) =
        if z.1-z.2 = q then amp d * extract (grid A B) u z y else 0 := by
    have a := four_orth (z.1-z.2) q
    calc
      _ = dot (four (z.1-z.2)) (four q) * (amp d * extract (grid A B) u z y) := by
        rw [dot,sum_mul]
        refine sum_congr rfl fun t _ => ?_
        rw [map_mul,amp_real];ring
      _ = _ := by rw [a];split <;> simp
  simp only [k,Fintype.sum_prod_type,Pi.smul_apply,smul_eq_mul,sum_apply,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single (i-q)]
  · rw [sub_sub_cancel,if_pos rfl];rfl
  · exact fun j _ n => if_neg (by intro p;apply n;rw [← p,sub_sub_cancel])
  simp

end ClockNetwork.Witness
