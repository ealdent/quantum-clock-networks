import SplitCrossLayer
import SplitAllKernel

/-! # A layer of exact data measures an arbitrary signed longitudinal kernel -/
noncomputable section
namespace ADM.Split.CrossTest
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Repeat EvenNode TransverseShift
open Dispersion (Axial)
open AxialData
open ShiftFlow (vary)
variable {n : ℕ} {u v : R} {a f w : Cell n → ℝ}

open AllKernel (kernel DK Normalized)
variable {ι : Type} {S : Finset ι} {b : ι → ℝ} {o : ι → Near}

def Parallel (n : ℕ) (S : Finset ι) (o : ι → Near) :=
  ∀ i ∈ S, ∀ j : I, j ≠ 0 → rot n ((o i).steps n) j = 0

def Reproduce (n : ℕ) (S : Finset ι) (b : ι → ℝ) (o : ι → Near) :=
  ∀ f : Cell n → ℝ, Axial f → ∑ i ∈ S, b i * f (rot n ((o i).steps n)) = f 0

theorem slice_grid (hb : Normalized S b) (o : ι → Near) (n : ℕ) :
    OnGrid (slice n) ∧ ∀ X, (kernel S b o X).grid n (slice n) = 0 := by
  have h := (shell (spike_axial n)).1
  refine ⟨h,fun X => ?_⟩
  have hz : Flat (slice n) := flat_data _ _ _ _
  rw [AllKernel.flat_grid hz hb]
  exact (congrFun (eval_grid n _) _).symm.trans (h.2.2 X)

theorem response (hb : Normalized S b) (ho : Parallel n S o) (hf : Axial f) :
    poisson ((kernel S b o (cross (modulate f))).grid n)
      ((kernel S b o Y).grid n) (slice n) =
      mass n * (f 0 - ∑ i ∈ S, b i * f (rot n ((o i).steps n))) := by
  have hz : Flat (slice n) := flat_data _ _ _ _
  rw [AllKernel.bracket_sum hz hb hb, mul_sub]

  congr 1
  · trans ∑ i ∈ S, b i * (mass n * f 0)
    · apply sum_congr rfl
      intro i hi
      rw [first_layer hf _ (ho i hi 1 (by decide))]
    · rw [←Finset.sum_mul, show ∑ i ∈ S, b i = 1 from hb,one_mul]
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [second_layer hf _ (ho i hi 1 (by decide))]
  ring

theorem reproduce_iff (hn : 20 ≤ n) (hb : Normalized S b) (ho : Parallel n S o) :
    (∀ f : Cell n → ℝ, Axial f → poisson ((kernel S b o (cross (modulate f))).grid n)
      ((kernel S b o Y).grid n) (slice n) = 0) ↔ Reproduce n S b o := by
  unfold Reproduce
  refine forall_congr' fun f => forall_congr' fun hf => ?_
  rw [response hb ho hf,mul_eq_zero,or_iff_right (mass_pos hn).ne',sub_eq_zero,eq_comm]

#print axioms slice_grid
#print axioms response
#print axioms reproduce_iff

end ADM.Split.CrossTest
