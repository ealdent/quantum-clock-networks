import Formal.ClockBandClockThreshold

/-!
The two one-clock partial traces are maximally mixed,
including after any diagonal rotation. The matched block
itself is allowed to carry many orthogonal modes.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BandClock
open Readout Resonance Register Offset Apparatus Grouped

open OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open ToneRead (spin signed)
open scoped ComplexConjugate Kronecker
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {r d n : ℕ} {i j : Fin d} {s t : ℝ} {f e : Bool}
variable {x y : Site d} {m l : Fin r}


theorem population (p : 0 < r) (i : Fin d) :
    band d r (i,i) (i,i) = (d:ℂ)⁻¹ := by
  simp only [band,Matrix.sum_apply,Matrix.smul_apply,ray,Matrix.vecMulVec_apply,
    Pi.star_apply,Complex.star_def,diagonal,cancel,Complex.real_smul,mul_one,
    sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,amount]
  have u : (r:ℂ) ≠ 0 := by exact_mod_cast p.ne'
  have v : (d:ℂ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt).ne'
  push_cast
  field_simp

variable {z : Site d → ℂ}

theorem rotated (p : 0 < r) (g : UnitPhases z) (i : Fin d) :
    EnergyShell.rotate z (band d r) (i,i) (i,i) = (d:ℂ)⁻¹ := by
  rw [EnergyShell.rotate,population p,mul_right_comm,unit_cancel g,one_mul]

theorem supported (a : EnergyShell.rotate z (band d r) x y ≠ 0) :
    x.1 = x.2 ∧ y.1 = y.2 :=
  present (right_ne_zero_of_mul (left_ne_zero_of_mul a))

theorem left (p : 0 < r) (g : UnitPhases z) (i j : Fin d) :
    ∑ k, EnergyShell.rotate z (band d r) (i,k) (j,k) = if i = j then (d:ℂ)⁻¹ else 0 := by
  by_cases e : i = j
  · subst j
    rw [if_pos rfl,sum_eq_single_of_mem i (mem_univ _),rotated p g]
    exact fun k _ n => Classical.byContradiction fun a => n (supported a).1.symm
  rw [if_neg e]
  exact sum_eq_zero fun k _ => Classical.byContradiction fun a =>
    e ((supported a).1.trans (supported a).2.symm)

theorem right (p : 0 < r) (g : UnitPhases z) (i j : Fin d) :
    ∑ k, EnergyShell.rotate z (band d r) (k,i) (k,j) = if i = j then (d:ℂ)⁻¹ else 0 := by
  by_cases e : i = j
  · subst j
    rw [if_pos rfl,sum_eq_single_of_mem i (mem_univ _),rotated p g]
    exact fun k _ n => Classical.byContradiction fun a => n (supported a).1
  rw [if_neg e]
  exact sum_eq_zero fun k _ => Classical.byContradiction fun a =>
    e ((supported a).1.symm.trans (supported a).2)

end ClockNetwork.BandClock
