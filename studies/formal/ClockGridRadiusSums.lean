import Formal.ClockGridRadiusBudget

/-!
If the denominator exceeds twice the largest displacement summed across the batch, equality of perturbed sums is equivalent to two integer equalities.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.GridRadius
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

variable {L D : ℕ} {o z : Fin d} {w : Fin d → ℕ}

variable {X Y : I → Fin d}

open CompactGrid (Supports Least)
open FiniteLadder (OnGrid)
open SumCapacity (Can)
variable {v : Fin d → ℤ} {R : ℕ}


def Fits (v : Fin d → ℤ) (R : ℕ) := ∀ i, |v i| ≤ (R:ℤ)

def Ends (v : Fin d → ℤ) := ∀ i, i.val = 0 ∨ i.val+1 = d → v i = 0

theorem bound (b : Fits v R) (X : I → Fin d) :
    |offset v X| ≤ (Fintype.card I:ℤ)*R := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa using sum_le_sum (s:=univ) fun k _ => b (X k)

theorem together (D : ℕ) (h : pos X = pos Y ∧ offset v X = offset v Y) :
    PhaseDrift.frequency (code D v) X = PhaseDrift.frequency (code D v) Y := by
  rw [split,split,h.1,h.2]

theorem apart (b : Fits v R) (m : 2*Fintype.card I*R < D) (u : pos X < pos Y) :
    PhaseDrift.frequency (code D v) X < PhaseDrift.frequency (code D v) Y := by
  have a := (abs_le.mp (bound b X)).2
  have c := (abs_le.mp (bound b Y)).1
  have t : (2:ℤ)*Fintype.card I*R < D := by exact_mod_cast m
  have f : (pos X:ℤ)*D + D ≤ (pos Y:ℤ)*D := by
    rw [← add_one_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast u) (by positivity)
  have z : (pos X:ℤ)*D + offset v X < (pos Y:ℤ)*D + offset v Y := by
    linarith only [a,c,t,f]
  have dp : 0 < D := by omega
  rw [split,split,← mul_lt_mul_iff_of_pos_right (by positivity : (0:ℝ) < D),
    add_mul,add_mul,div_mul_cancel₀ _ (by positivity),div_mul_cancel₀ _ (by positivity)]
  exact_mod_cast z

theorem separate (b : Fits v R) (m : 2*Fintype.card I*R < D) :
    PhaseDrift.frequency (code D v) X = PhaseDrift.frequency (code D v) Y ↔
      pos X = pos Y ∧ offset v X = offset v Y := by
  refine ⟨fun e => ?_,together D⟩
  have t := le_antisymm (le_of_not_gt fun l => (apart b m l).ne e.symm)
    (le_of_not_gt fun l => (apart b m l).ne e)
  have dp : 0 < D := by omega
  rw [split,split,t,add_right_inj,div_left_inj' (by positivity : (D:ℝ) ≠ 0)] at e
  exact ⟨t,by exact_mod_cast e⟩

end ClockNetwork.GridRadius
