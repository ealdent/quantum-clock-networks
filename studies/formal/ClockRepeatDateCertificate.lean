import Formal.ClockRepeatDateTable

/-!
The signed pair of edges satisfies the real skew cubic certificate. The proof uses only counted sums of integers.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RepeatDate
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open UnitaryAverage (BasisChange)
open PortAverage (input)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y] {U : Mat X} {x : X → ℂ}
variable {F G : Fin 4 → X → ℂ} {p q σ : Equiv.Perm (Fin 4)}
variable {f g : ℕ → X → ℂ} {d t n i j k l s : ℕ}
local instance (priority := 2000) : DecidableEq (Fin 4) :=
  fun i j => Classical.propDecidable (i=j)

def arrows (p : Perm) : ℂ := (edge (p 2) (p 3) : ℂ)

def second (p : Perm) : ℂ := (row (p 2) (p 3) : ℂ)

theorem arrows_link (p q : Perm) :
    arrows (p⁻¹ * q) = (link (p 2) (p 3) (q 2) (q 3) : ℂ) := by
  unfold arrows edge link hit
  simp only [Equiv.Perm.mul_apply,Fin.val_inj,show ∀ i j, p⁻¹ i = j ↔ i = p j from
    fun i j => p.symm_apply_eq]

theorem weight_int (v : Port → Port → ℤ) :
    weight (fun p : Perm => (v (p 2) (p 3) : ℂ)) =
    ((2*pairs (fun i j => v i j * v i j) : ℤ) : ℝ) := by
  apply Complex.ofReal_injective
  rw [← dot_self,Complex.ofReal_intCast,← sum_int]
  simp only [dot,map_intCast,Int.cast_mul]

theorem certificate : Rule arrows second := by
  refine ⟨fun _ => map_intCast _ _,fun _ => map_intCast _ _,fun p => ?_,?_,fun p => ?_,?_,?_⟩
  · have e := arrows_link p 1
    rw [mul_one] at e
    rw [e,arrows]
    simp only [link,edge,hit,Equiv.Perm.one_apply,eq_comm (a:=(2:Port).val),
      eq_comm (a:=(3:Port).val),Int.cast_sub]
    ring
  · funext p
    have g := (table (p 2) (p 3) (fun e => (by change (2:Fin 4) ≠ 3; omega : (2:Port) ≠ 3)
      (p.injective (Fin.val_inj.mp e)))).1
    simp only [conv,arrows_link]
    simp only [arrows,← Int.cast_mul,second]
    exact (sum_int (fun i j => edge i j * link i j (p 2) (p 3))).trans
      (congrArg (fun x : ℤ => (x : ℂ)) g)
  · have g := (table (p 2) (p 3) (fun e => (by change (2:Fin 4) ≠ 3; omega : (2:Port) ≠ 3)
      (p.injective (Fin.val_inj.mp e)))).2
    simp only [conv,arrows_link,second,← Int.cast_mul]
    rw [sum_int (fun i j => row i j * link i j (p 2) (p 3)),g,arrows]
    norm_num
  · unfold arrows
    rw [weight_int edge,norms.1]
    norm_num
  unfold second
  rw [weight_int row,norms.2]
  norm_num

end ClockNetwork.RepeatDate
