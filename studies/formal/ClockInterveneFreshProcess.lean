import Formal.ClockIntervenePlusCircuit

/-! Operate on a possibly entangled switch. Exactly uniform output blocks follow from a matrix condition on the local channel. All finite outside systems are allowed. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Internal
open scoped Classical
variable {A B O : Type} {m : ℕ}
namespace Renew
open Bridge
variable {I J D L : Type}
variable [Fintype I] [Fintype D]

def uniform (V : Send I I D) := ∀ q i j,
  ∑ d, V i q d * conj (V j q d) = (Fintype.card I:ℂ)⁻¹ * diagOne i j

def run (V : Send I I D) (R : Table (I × A)) :=
  port (Equiv.prodComm _ _) (emit (port (Equiv.prodComm _ _) R) V)

theorem entry (V : Send I I D) (R : Table (I × A)) (q w : I) (x y : A) :
    run V R (q,x) (w,y) =
      ∑ i, ∑ j, R (i,x) (j,y) * ∑ d, V i q d * conj (V j w d) := rfl

theorem physical [Nonempty I] {V : Send I I D} (g : uniform V) : Isometry V := by
  intro i j
  simp only [g _ i j,sum_const,card_univ,nsmul_eq_mul,← mul_assoc,
    mul_inv_cancel₀ card_posC,one_mul]

theorem state [Fintype A] {R : Table (I × A)} (s : State R) {V : Send I I D}
    (k : Isometry V) : State (run V R) :=
  Filter.relabel_state _ (emit_state (Filter.relabel_state _ s) k)

theorem stationary {R : Table (I × A)} {H : A → ℝ} (s : Invariant (fun x => H x.2) R)
    (V : Send I I D) : Invariant (fun x => H x.2) (run V R) := by
  rintro ⟨q,x⟩ ⟨w,y⟩ h
  rw [entry]
  exact sum_eq_zero fun i _ => sum_eq_zero fun j _ => by rw [s (i,x) (j,y) h,zero_mul]

theorem unchanged (R : Table (I × A)) {V : Send I I D} (k : Isometry V) :
    right (run V R) = right R := by
  funext x y
  simp only [right,entry]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp [← mul_sum,k i,diagOne]

def good (V : Send I I D) (R : Table (I × A)) :=
  ∀ q x y, run V R (q,x) (q,y) = (Fintype.card I:ℂ)⁻¹ * right R x y

theorem every {V : Send I I D} (s : uniform V) (R : Table (I × A)) : good V R := by
  intro q x y
  simp only [entry,s q,right,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp [diagOne,mul_comm]

theorem fresh_commands {V : Send (Question m) (Question m) D} (s : uniform V)
    (R : Table (Question m × A)) : Fresh (run V R) (right R) := by
  intro q x y
  rw [block,portion,ofReal_inv,ofReal_natCast]
  exact every s R q x y
end Renew
end Internal
end Decision

end ClockNetwork.Intervene.Visibility
