import TorusSharpForceGaussian
import TorusSharpForceLadder

/-! # Exact derivative/canonical-commutator identity in physical matrix entries -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open MeasureTheory
open scoped Topology Real InnerProductSpace ComplexConjugate
open AntiWick.Infinite (AllMode AllOcc neutral ket law matrix coeff)
open Osgood (Detector axis Line)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000

open AntiWick (basis)
open AntiWick.Infinite (analyze_basis mode_ae weak_integrable)
open Osgood (score CF)

variable {i : Fin 5} {a : ℂ} {A B : Detector}

private def entry (A : Detector) (μ ν : Occ) : CF AllMode := fun z =>
  coeff μ.val z * (A.value z : ℂ) * conj (coeff ν.val z)

private theorem entry_int (A : Detector) (μ ν : Occ) :
    Integrable (entry A μ ν) (law AllMode) := by
  have he := weak_integrable A.value A.measurable A.bounded
    (basis AllMode μ.val) (basis AllMode ν.val)
  rw [analyze_basis,analyze_basis] at he
  refine he.congr ?_
  filter_upwards [mode_ae μ.val,mode_ae ν.val] with z h k
  rw [h,k,starRingEnd_self_apply]
  rfl

private theorem entry_score (A : Detector) (i : Fin 5) (a : ℂ) (μ ν : Occ) :
    (fun z => score (mode i) a z * entry A μ ν z) = fun z =>
      (conj a * amp (num i μ + 1)) * entry A (up i μ) ν z +
      (a * amp (num i ν + 1)) * entry A μ (up i ν) z := by
  funext z
  have h := congrArg (starRingEnd ℂ) (slot_raise i ν z)
  rw [map_mul,map_mul,conj_amp] at h
  unfold score entry
  linear_combination -(conj a * (A.value z : ℂ) * conj (coeff ν.val z)) * (slot_raise i μ z)
    - (a * coeff μ.val z * (A.value z : ℂ)) * h

private theorem entry_deriv (hd : SlotDeriv i a A B) (μ ν : Occ) :
    Line (axis (mode i) a) (entry A μ ν) (fun z =>
      ((a * amp (num i μ)) * entry A (down i μ) ν z + entry B μ ν z) +
      (conj a * amp (num i ν)) * entry A μ (down i ν) z) := by
  have h : Line (axis (mode i) a) (fun z => (A.value z:ℂ)) (fun z => (B.value z:ℂ)) :=
    fun z => (hd z).ofReal_comp
  intro z
  refine ((((slot_lower i a μ).mul h).mul (slot_lower i a ν).star) z).congr_deriv ?_
  simp only [entry,map_mul,conj_amp]
  ring

/-- Weak differentiation obtained by integration by parts against a single
Gaussian, with no regularity required in any spectator variable. -/
theorem SlotDeriv.matrix (hd : SlotDeriv i a A B) (μ ν : Occ) :
    AntiWick.Infinite.matrix B.value μ.val ν.val =
      ((conj a * amp (num i μ + 1)) * AntiWick.Infinite.matrix A.value (up i μ).val ν.val +
      (a * amp (num i ν + 1)) * AntiWick.Infinite.matrix A.value μ.val (up i ν).val) -
      ((a * amp (num i μ)) * AntiWick.Infinite.matrix A.value (down i μ).val ν.val +
      (conj a * amp (num i ν)) * AntiWick.Infinite.matrix A.value μ.val (down i ν).val) := by
  have h₁ := (entry_int A (down i μ) ν).const_mul (a * amp (num i μ))
  have h₂ := (entry_int A μ (down i ν)).const_mul (conj a * amp (num i ν))
  have h₃ := (entry_int A (up i μ) ν).const_mul (conj a * amp (num i μ + 1))
  have h₄ := (entry_int A μ (up i ν)).const_mul (a * amp (num i ν + 1))
  have hs : Integrable (fun z => score (mode i) a z * entry A μ ν z) (law AllMode) := by
    rw [entry_score]
    exact h₃.add h₄
  have h₁B : Integrable (fun z => (a * amp (num i μ)) * entry A (down i μ) ν z +
      entry B μ ν z) (law AllMode) := h₁.add (entry_int B μ ν)
  have h := gaussian_slot (mode i) a (entry_deriv hd μ ν) (entry_int A μ ν)
    (h₁B.add h₂) hs
  rw [entry_score,integral_add h₁B h₂,integral_add h₁ (entry_int B μ ν),
    integral_add h₃ h₄,integral_const_mul,integral_const_mul,integral_const_mul,integral_const_mul] at h
  unfold entry at h
  unfold AntiWick.Infinite.matrix
  linear_combination h

#print axioms SlotDeriv.matrix
end ADM.Quantum.Sharp.Free
