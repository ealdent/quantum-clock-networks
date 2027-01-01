import TorusSharpForceBase
import TorusOccupationRaise

/-! # Raw Gaussian coordinates on occupation kets in the physical sector -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open MeasureTheory
open scoped Topology Real InnerProductSpace ComplexConjugate
open AntiWick.Infinite (AllMode AllOcc neutral ket law matrix coeff)
open Osgood (Detector axis Line)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000

open AntiWick.Infinite.Occupation (coeff_raise)
open Osgood (line_coord)

/-- Multiplication by the coordinate and raising a neutral occupation. -/
theorem slot_raise (i : Fin 5) (μ : Occ) (z : AllMode → ℂ) :
    amp (num i μ + 1) * coeff (up i μ).val z = z (mode i) * coeff μ.val z := by
  simpa only [amp,num,Nat.cast_add,Nat.cast_one] using coeff_raise (mode i) μ.val z

private theorem slot_count (i : Fin 5) (μ : Occ) (z : AllMode → ℂ) :
    z (mode i) * (amp (num i μ) * coeff (down i μ).val z) =
      (num i μ : ℂ) * coeff μ.val z := by
  by_cases hm : mode i ∈ μ.val
  · obtain ⟨ν,rfl⟩ : ∃ ν, μ = up i ν := ⟨_,(up_down i μ hm).symm⟩
    rw [down_up,num_up,mul_left_comm,← slot_raise,← mul_assoc,amp_sq]
  · simp [num_zero hm]

private theorem slot_absent {i : Fin 5} (μ : AllOcc) (h : mode i ∉ μ)
    (a : ℂ) (z : AllMode → ℂ) (t : ℝ) :
    coeff μ (z + t • axis (mode i) a) = coeff μ z := by
  suffices Bargmann.mono μ (z + t • axis (mode i) a) = Bargmann.mono μ z by
    rw [coeff,coeff,this]
  induction μ using Multiset.induction_on with
  | empty => rfl
  | cons k μ ih =>
    obtain ⟨hk,hμ⟩ := not_or.mp (mt Multiset.mem_cons.mpr h)
    rw [Bargmann.mono_cons,Bargmann.mono_cons,ih hμ]
    simp [axis,Ne.symm hk]

/-- Differentiation along a real line through a complex shear label is
exactly lowering on the corresponding normalized holomorphic coefficient. -/
theorem slot_lower (i : Fin 5) (a : ℂ) (μ : Occ) :
    Line (axis (mode i) a) (coeff μ.val)
      (fun z => a * (amp (num i μ) * coeff (down i μ).val z)) := by
  suffices ∀ n : ℕ, ∀ ν : Occ, num i ν = n →
      Line (axis (mode i) a) (coeff ν.val)
        (fun z => a * (amp (num i ν) * coeff (down i ν).val z)) from this _ μ rfl
  intro n
  induction n with
  | zero =>
    intro ν hν z
    have hn : mode i ∉ ν.val := Multiset.count_eq_zero.mp hν
    simp_rw [slot_absent ν.val hn,hν,amp_zero,zero_mul,mul_zero]
    exact hasDerivAt_const _ _
  | succ n ih =>
    intro ν hν
    have hm : mode i ∈ ν.val := by
      by_contra e
      exact Nat.succ_ne_zero _ (hν.symm.trans (num_zero e))
    obtain ⟨ξ,rfl⟩ : ∃ ξ, ν = up i ξ := ⟨_,(up_down i ν hm).symm⟩
    rw [num_up] at hν
    have hξ := ih ξ (Nat.succ.inj hν)
    intro z
    have hn : amp (num i ξ + 1) ≠ 0 := by
      apply Complex.ofReal_ne_zero.mpr
      positivity
    have hd := (((line_coord (axis (mode i) a) (mode i)).mul hξ) z).div_const
      (amp (num i ξ + 1))
    have eq (w : AllMode → ℂ) :
        w (mode i) * coeff ξ.val w / amp (num i ξ + 1) = coeff (up i ξ).val w := by
      rw [← slot_raise,mul_div_cancel_left₀ _ hn]
    simp_rw [eq] at hd
    refine hd.congr_deriv ?_
    rw [axis,Pi.single_eq_same,down_up,num_up,mul_left_comm (z (mode i)) a,slot_count,
      div_eq_iff hn]
    have hs := amp_sq (num i ξ + 1)
    rw [Nat.cast_add,Nat.cast_one] at hs
    linear_combination -a * coeff ξ.val z * hs

#print axioms slot_raise
#print axioms slot_lower
end ADM.Quantum.Sharp.Free
