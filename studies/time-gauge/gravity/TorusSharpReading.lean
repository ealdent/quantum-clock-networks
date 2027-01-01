import TorusSharpCompare
import TorusSharpOrder
import TorusSharpSpectator

/-! # Decoding the neutral oscillator with arbitrary spectators -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open AntiWick (Fock)
open AntiWick.Infinite (neutral physical_selfAdjoint)
open Osgood (Detector)
open NormalField (Op)
variable {a b k h : ℝ} {i : Fin 5}

def decoded (ha : 0 < a) (hk : 0 < k) (A : Detector) (n : ℕ) :=
  Polynomial.aeval A.act (polynomials ha hk n)

theorem decoded_self (ha : 0 < a) (hk : 0 < k) (A : Detector) (n : ℕ) :
    IsSelfAdjoint (decoded ha hk A n) :=
  polynomial_self (physical_selfAdjoint _ _ _ A.invariant) _

/-- Each neutral occupation picks a copy of the one-mode Hilbert space.
Several occupations can pick the same copy. -/
structure Reading (ha : 0 < a) (k : ℝ) (i : Fin 5) (A : Detector) (L : Op D) (b : ℝ) where
  sector : Occ → Fock Unit →ₗᵢ[ℂ] ↥neutral
  phase : Occ → ℂ
  nonzero : ∀ μ, phase μ ≠ 0
  basis : ∀ μ, sector μ (number (num i μ)) = phase μ • j (e μ)
  step : ∀ μ, sector μ (ladder (num i μ)) = phase μ • (b:ℂ) • j (L (e μ))
  maps : ∀ μ v, A.act (sector μ v) = sector μ (oneMeter ha k v)

namespace Reading

variable {A : Detector} {L : Op D} {ha : 0 < a}
  (R : Reading ha k i A L b)

theorem dense : Dense ((Submodule.span ℂ (⋃ μ, Set.range (R.sector μ))) : Set ↥neutral) := by
  refine Dense.mono ?_ (show Dense (Set.range j) from j_dense)
  rintro _ ⟨x,rfl⟩
  let K := Submodule.span ℂ (⋃ μ, Set.range (R.sector μ))
  change j x ∈ K
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact K.zero_mem
  | add x y hx hy => rw [map_add]; exact K.add_mem hx hy
  | single μ c =>
    rw [single_eq,map_smul]
    apply K.smul_mem
    apply Submodule.subset_span
    exact Set.mem_iUnion.mpr ⟨μ,(R.phase μ)⁻¹ • number (num i μ),
      by rw [map_smul,R.basis,inv_smul_smul₀ (R.nonzero μ)]⟩

theorem intertwines (hk : 0 < k) (n : ℕ) (μ : Occ) (v : Fock Unit) :
    decoded ha hk A n (R.sector μ v) = R.sector μ (oneRead ha hk n v) :=
  intertwine (R.sector μ) _ _ (R.maps μ) _ v

include R

theorem compare (hk : 0 < k) (n m : ℕ) (hn : n ≤ m) (x : ↥neutral) :
    ‖decoded ha hk A n x‖^2 ≤ 2*(‖decoded ha hk A m x‖^2 + ‖x‖^2) :=
  quadratic_of_fibers R.sector R.dense _ _ (decoded_self ha hk A n) (decoded_self ha hk A m)
    (fun _ => oneRead ha hk n) (fun _ => oneRead ha hk m)
    (R.intertwines hk n) (R.intertwines hk m) (fun _ => one_compare ha hk hn) x

theorem on_basis (hk : 0 < k) (μ : Occ) :
    Tendsto (fun n => decoded ha hk A n (j (e μ))) atTop (𝓝 ((b:ℂ) • j (L (e μ)))) := by
  have h := ((R.sector μ).continuous.tendsto _).comp (polynomial_number ha hk (num i μ))
  change Tendsto (fun n => R.sector μ (oneRead ha hk n (number (num i μ)))) atTop
    (𝓝 (R.sector μ (ladder (num i μ)))) at h
  simpa only [← R.intertwines hk,R.basis,R.step,map_smul,
    inv_smul_smul₀ (R.nonzero μ)] using h.const_smul (R.phase μ)⁻¹

theorem on_core (hk : 0 < k) (x : D) :
    Tendsto (fun n => decoded ha hk A n (j x)) atTop (𝓝 ((b:ℂ) • j (L x))) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simpa only [map_add,smul_add] using hx.add hy
  | single μ c =>
    simp only [single_eq,map_smul]
    rw [smul_comm (b:ℂ) c]
    exact (R.on_basis hk μ).const_smul c

end Reading

#print axioms decoded_self
#print axioms Reading.dense
#print axioms Reading.intertwines
#print axioms Reading.compare
#print axioms Reading.on_basis
#print axioms Reading.on_core

end ADM.Quantum.Sharp.Free
