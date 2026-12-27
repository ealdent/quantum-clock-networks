import Formal.ClockTwoReadLower

/-!
In the central sum group of a regular ladder, the second Fourier character runs backwards. At twice the rank one frequency is already orthogonal to every product column.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.TwoRead
open Readout Resonance Register Offset Apparatus Grouped

open BandDetune BandClock OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open ToneRead (spin signed)
open scoped ComplexConjugate Kronecker
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {r d n : ℕ} {i j : Fin d} {s t : ℝ} {f e : Bool}
variable {x y : Site d} {k l : Fin r}
variable {m c b K : ℕ}
variable {A B G : Fin d → ℝ} {δ η β : ℝ}
variable {F : Z → ℝ} {ρ : Mat Z}

open SumCapacity (Can)
attribute [-instance] Fintype.decidablePiFintype

variable {S T : Finset (Bool → Site d)} {X Y : Bool → Site d} {z : ℝ}


def opposite (i : Fin d) : Fin d := ⟨d-1-i.val,by omega⟩

def central (i : Fin d) (f : Bool) : Site d :=
  if f then (i,i) else (opposite i,opposite i)

section
local instance (priority := 2000) : DecidableEq Bool := fun a b => Classical.propDecidable (a=b)

theorem member (u : PhaseDrift.Live (band d r) X)
    (v : PhaseDrift.frequency (ExchangeRead.localFreq A) X = z) :
    X ∈ group A r z := mem_filter.mpr ⟨mem_univ _,u,v⟩

end

theorem inside (p : 0 < r) (i : Fin d) :
    central i ∈ group (FlatClock.first d) r ((d:ℝ)-1) := by
  refine member (fun k => ⟨central i k,?_⟩) ?_
  · have e (j : Fin d) : band d r (j,j) (j,j) ≠ 0 := by
      rw [population p]
      exact inv_ne_zero (by exact_mod_cast (Nat.zero_lt_of_lt i.isLt).ne')
    cases k <;> exact e _
  simp only [PhaseDrift.frequency,Fintype.sum_bool,central,Bool.false_eq_true,if_false,if_true,
    ExchangeRead.localFreq,FlatClock.first,opposite]
  rw [Nat.cast_sub (by omega : i.val ≤ d-1),Nat.cast_sub (Nat.succ_le_of_lt (Nat.zero_lt_of_lt i.isLt))]
  push_cast
  ring

theorem reverse (i : Fin d) (l : ℕ) :
    node (opposite i) ^ l = (root d ^ (d-1)) ^ l * conj (node i ^ l) := by
  have t : node (opposite i) * node i = root d ^ (d-1) := by
    rw [node,node,← pow_add,opposite]
    congr 1
    dsimp
    omega
  rw [← t,mul_pow,mul_assoc,BandClock.cancel,mul_one]

theorem absent (a : 2*r ≤ d) (k l : Fin r) :
    ∑ i : Fin d, (node i ^ r) * (node i ^ k.val * node (opposite i) ^ l.val) = 0 := by
  have p := characters (show l.val < d by omega) (show r+k.val < d by omega)
  rw [if_neg (by omega : l.val ≠ r+k.val)] at p
  calc
    _ = (root d ^ (d-1)) ^ l.val *
        ∑ i : Fin d, conj (node i ^ l.val) * node i ^ (r+k.val) := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [reverse,pow_add]
      ring
    _ = 0 := by rw [p,mul_zero]

end ClockNetwork.TwoRead
