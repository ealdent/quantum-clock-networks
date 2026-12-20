import Formal.ClockBandDetuneResult

/-!
For batches smaller than the radix, the count of each
level fits into one digit. Equality of the corresponding
natural numbers determines every count exactly.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FiniteLadder
open Readout Resonance Register Offset Apparatus Grouped

open BandDetune BandClock OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open ToneRead (spin signed)
open scoped ComplexConjugate Kronecker
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {r d n : ℕ} {i j : Fin d} {s t : ℝ} {f e : Bool}
variable {x y : Site d} {m l : Fin r}
variable {m c b K : ℕ}
variable {A B G : Fin d → ℝ} {δ η β : ℝ}
variable {F : Z → ℝ} {ρ : Mat Z}


def code (b : ℕ) (f : Fin d → ℕ) := ∑ i, f i * b ^ i.val

theorem split (b : ℕ) (f : Fin (d+1) → ℕ) :
    code b f = f 0 + code b (fun i : Fin d => f i.succ) * b := by
  rw [code,Fin.sum_univ_succ,code,sum_mul]
  simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ,mul_assoc]

theorem units {x y : ℕ} (e : x < b) : (x + y*b) % b = x := by
  rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt e]

theorem inject {x y : Fin d → ℕ} (p : 0 < b)
    (u : ∀ i, x i < b) (v : ∀ i, y i < b) (e : code b x = code b y) : x = y := by
  induction d with
  | zero => exact funext (fun i => Fin.elim0 i)
  | succ d ih =>
    rw [split,split b y] at e
    have a := congrArg (fun n => n % b) e
    dsimp only at a
    rw [units (u 0),units (v 0)] at a
    rw [a] at e
    have t := Nat.eq_of_mul_eq_mul_right p (Nat.add_left_cancel e)
    have z := ih (x:=fun i => x i.succ) (y:=fun i => y i.succ) (fun i => u i.succ) (fun i => v i.succ) t
    funext i
    cases i using Fin.cases with
    | zero => exact a
    | succ j => exact congrFun z j

end ClockNetwork.FiniteLadder
