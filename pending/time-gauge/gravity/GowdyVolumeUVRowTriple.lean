import GowdyVolumeUVRowHamiltonian
import GowdyVolumeUVTripleReg

/-! # The geometric turn on a global strong solution of the row equation -/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Product (Op Vacuum Space cutoff)
open VolumeUVProduct (Admissible implement implement_tendsto)
open Weyl (phase phase_add phase_norm phase_zero phase_cont)
open scoped InnerProductSpace ComplexConjugate
open History (Kin Dynamics)
open MeasureTheory VolumeUVDirect
open VolumeUVCdf (cdf)
open ArealFourier (fourier tensor tensor_norm tensor_ae)

open Set
variable {k a A s : ℝ} {r : ℝ → ℝ}
open Product (Word slot reference)
variable {f : Word ground} {b L U : ℝ}

variable {y : Radiation}

open ArealWindow (event event_ae)

theorem instantaneous_event {S : Set ℝ} (hS : MeasurableSet S) {x y : State}
    (hx : (x,y) ∈ instantaneous s b) :
    (event hS x,event hS y) ∈ instantaneous s b := by
  apply instantaneous_mem.mpr
  filter_upwards [instantaneous_mem.mp hx,event_ae hS x,event_ae hS y] with k hk hp hq
  rw [hp,hq]
  by_cases hm : k ∈ S
  · rw [indicator_of_mem hm,indicator_of_mem hm]
    exact hk
  · rw [indicator_of_notMem hm,indicator_of_notMem hm]
    exact (rowGraph s k b).zero_mem

theorem row_event {S : Set ℝ} (hS : MeasurableSet S) (x : State)
    (hx : x ∈ rowData s a) : event hS x ∈ rowData s a := by
  obtain ⟨hd,hg⟩ := mem_rowData.mp hx
  refine mem_rowData.mpr ⟨mem_allData.mp (allData_event hS x (mem_allData.mpr hd)),fun b => ?_⟩
  have ht := ((event (E := Radiation) hS).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt b
    (hd b).hasDerivAt
  have he : deriv (orbit s a (event hS x)) b = event hS (deriv (orbit s a x) b) := by
    rw [funext (orbit_event s a hS x)]
    exact ht.deriv
  rw [orbit_event,he,← map_smul]
  exact instantaneous_event hS (hg b)

theorem row_triple {B A C l u : ℝ} (hlu : l < u) (hl : B < A) (hr : A < C)
    (s c : ℝ) :
    ∃ x ∈ rowData s A, ‖x‖ = 1 ∧ (∀ᵐ k : ℝ, k ∉ Icc l u → x k = 0) ∧
      Turns (reading s A c x) B A C ∧ Triple (reading s A c x) B A C :=
  triple_of_dense hlu hl hr s c _ (rowData_dense s A) (row_event measurableSet_Icc)

theorem strong_triple {B A C l u : ℝ} (hlu : l < u) (hl : B < A) (hr : A < C)
    (s c : ℝ) :
    ∃ X : ℝ → State, X ∈ Dynamics.strongPaths (instantaneous s) ∧
      (∀ b, ‖X b‖ = 1) ∧ (∀ b, ∀ᵐ k : ℝ, k ∉ Icc l u → X b k = 0) ∧
      Turns (fun b => geo b (X b) c) B A C ∧ Triple (fun b => geo b (X b) c) B A C := by
  obtain ⟨x,hx,hn,hb,ht,ht'⟩ := row_triple hlu hl hr s c
  refine ⟨orbit s A x,hx,fun t => ((inFrame (fun r => s*r) A t).norm_map x).trans hn,
    fun t => ?_,ht,ht'⟩
  unfold orbit
  filter_upwards [inFrame_ae (fun r => s*r) A t x,hb] with k he hk hm
  rw [he,hk hm,map_zero,smul_zero]

#print axioms instantaneous_event
#print axioms row_event
#print axioms row_triple
#print axioms strong_triple

end ADM.Gowdy.VolumeUV
