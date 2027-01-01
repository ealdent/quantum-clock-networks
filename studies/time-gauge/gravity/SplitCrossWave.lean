import SplitCrossBracket
import SplitTransverseWave
import SplitEvenWick

/-! # A single smooth vacuum profile defeats every two-sided blend -/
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

open TransverseWave (shape c)
def wave (n : ℕ) := testData (sample n shape)
def X := cross (c * TransverseWave.w)
def Y := cross TransverseWave.w

theorem weight_sample (n : ℕ) : weight (sample n shape) = sample n c := by
  funext x
  simp only [weight, sample, TransverseWave.c, map_pow, map_add]
  rfl

theorem smooth_pair (n : ℕ) (r s : ℝ) :
    poisson ((blend r X).grid n) ((blend s Y).grid n) (wave n) =
      energy (eight.steps n) (sample n c) (sample n TransverseWave.w) := by
  rw [←weight_sample]
  exact bracket (TransverseWave.shape_axial n)
    (by rw [weight_sample]; exact map_mul (gridCoeff n) _ _) TransverseWave.w_axis r s

theorem smooth_positive (hn : 20 ≤ n) (r s : ℝ) :
    OnGrid (wave n) ∧ (∀ t Z, (blend t Z).grid n (wave n) = 0) ∧
    0 < poisson ((blend r X).grid n) ((blend s Y).grid n) (wave n) := by
  rw [smooth_pair]
  have h := shell (TransverseWave.shape_axial n)
  exact ⟨h.1,h.2,energy_pos (TransverseWave.witness hn)⟩

def signal (n : ℕ) (d r s : ℝ) :=
  Grid.gram 1 (Semi.Test.D d (Semi.raw [DB r X] d (wave n)) (Semi.raw [DB s Y] d (wave n)) 1)

theorem signal_eq {d : ℝ} (hd : d ≠ 0) (n : ℕ) (r s : ℝ) :
    signal n d r s =
      (energy (eight.steps n) (sample n c) (sample n TransverseWave.w) : ℂ) := by
  rw [signal,EvenWick.dd_commutator _ hd,smooth_pair]

theorem signal_positive (hn : 20 ≤ n) {d : ℝ} (hd : d ≠ 0) (r s : ℝ) :
    0 < (signal n d r s).re := by
  rw [signal_eq hd,Complex.ofReal_re]
  exact energy_pos (TransverseWave.witness hn)

theorem signal_limit (d r s : ℕ → ℝ) (hd : ∀ j, d j ≠ 0) :
    Tendsto (fun j => (signal j (d j) (r j) (s j)).re / mesh j ^ 2) atTop (𝓝 80) := by
  simp only [signal_eq (hd _),Complex.ofReal_re]
  exact TransverseWave.limit

#print axioms weight_sample
#print axioms smooth_pair
#print axioms smooth_positive
#print axioms signal_eq
#print axioms signal_positive
#print axioms signal_limit

end ADM.Split.CrossTest
