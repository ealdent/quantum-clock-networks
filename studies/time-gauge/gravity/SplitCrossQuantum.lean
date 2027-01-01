import SplitCrossRigidity

/-! # Quantum rigidity and the common response of every separated longitudinal kernel -/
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

open PointDD (origin localShift)

open Semi (raw)
variable {d : ℝ}

def measured (n : ℕ) (S : Finset ι) (b : ι → ℝ) (o : ι → Near) (d : ℝ)
    (X Y : Vec R) :=
  Grid.gram 1 (Semi.Test.D d (raw [DK S b o X] d (slice n))
    (raw [DK S b o Y] d (slice n)) 1)

theorem quantum_classify (hn : 20 ≤ n) (hd : d ≠ 0) (hb : Normalized S b)
    (ho : Parallel n S o) :
    (∀ X Y : Vec R, measured n S b o d X Y = 0) ↔
      ∀ X : Vec R, (kernel S b o X).grid n = (localShift X).grid n := by
  simp only [measured,AllKernel.dd_commutator _ hd,Complex.ofReal_eq_zero]
  exact classify hn hb ho

theorem separated (hb : Normalized S b) (ho : Parallel n S o)
    (hs : ∀ i ∈ S, b i ≠ 0 → rot n ((o i).steps n) 0 ≠ 0) :
    poisson ((kernel S b o (cross (modulate (layer n)))).grid n)
      ((kernel S b o Y).grid n) (slice n) = mass n := by
  have ha : Axial (layer n) := by intro x y e; simp only [layer,e]
  have hi : (∑ i ∈ S, b i * layer n (rot n ((o i).steps n))) = 0 := by
    apply sum_eq_zero
    intro i hi
    by_cases hz : b i = 0
    · rw [hz,zero_mul]
    rw [layer,if_neg (hs i hi hz),mul_zero]
  rw [response hb ho ha,hi,sub_zero,show layer n 0 = 1 by simp [layer],mul_one]

theorem quantum_separated (hn : 20 ≤ n) (hd : d ≠ 0) (hb : Normalized S b)
    (ho : Parallel n S o) (hs : ∀ i ∈ S, b i ≠ 0 → rot n ((o i).steps n) 0 ≠ 0) :
    OnGrid (slice n) ∧ (∀ Z, (kernel S b o Z).grid n (slice n) = 0) ∧
    measured n S b o d (cross (modulate (layer n))) Y = (mass n : ℂ) ∧
    0 < mass n := by
  have h := slice_grid hb o n
  refine ⟨h.1,h.2,?_,mass_pos hn⟩
  rw [measured,AllKernel.dd_commutator _ hd,separated hb ho hs]

#print axioms quantum_classify
#print axioms separated
#print axioms quantum_separated

end ADM.Split.CrossTest
