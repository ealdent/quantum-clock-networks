import Formal.ClockOffsetUnitary

/-!
Let a zero-energy pointer have the same alphabet as
the two clocks. Controlled phases on its Fourier modes
implement exact translations of its label.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

open scoped ComplexConjugate
variable (B : Family (ZMod d) X)
def attach (u : X → ℂ) (v : ZMod d → ℂ) (p : X × ZMod d) := u p.1*v p.2

theorem product_dot (u a : X → ℂ) (v b : ZMod d → ℂ) :
    dot (attach u v) (attach a b) = dot u a * dot v b := by
  rw [dot,dot,dot,Fintype.sum_prod_type,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun y _ => by simp only [attach,map_mul];ring

def modes : Family (ZMod d × ZMod d) (X × ZMod d) where
  vec p := attach (B.vec p.1) (four p.2)
  orth i j := by
    rw [product_dot,B.orth,four_orth]
    by_cases h : i.1 = j.1 <;> by_cases k : i.2 = j.2 <;> simp [Prod.ext_iff,h,k]

def tune (p : ZMod d × ZMod d) := -(p.1 * p.2)
def write := gate (modes B) tune

theorem coordinate (s : ZMod d) : Meter.ket s = expand four (four (-s)) := by
  funext y
  have k : expand four (four (-s)) y = dot (four s) (four y) := by
    refine sum_congr rfl fun i _ => ?_
    rw [four_neg,four_flip i y]
  rw [k,four_orth];simp [Meter.ket]

theorem tagged (s j : ZMod d) :
    attach (B.vec s) (Meter.ket j) =
      ∑ i, (four (-j) i) • (modes B).vec (s,i) := by
  funext z
  rw [coordinate,attach,expand,mul_sum,sum_apply]
  exact sum_congr rfl fun i _ => by
    change _ = four (-j) i * (B.vec s z.1 * four i z.2)
    ring

theorem translate_pointer (s j : ZMod d) :
    write B (attach (B.vec s) (Meter.ket j)) =
      attach (B.vec s) (Meter.ket (j+s)) := by
  rw [tagged,tagged,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul,write,gate_vec,smul_smul]
  have h : four (-j) i * phase false (tune (s,i)) = four (-(j+s)) i := by
    rw [four,four,neg_add,add_mul,phase_add,tune,neg_mul s,mul_assoc]
  rw [h]

end ClockNetwork.Offset
