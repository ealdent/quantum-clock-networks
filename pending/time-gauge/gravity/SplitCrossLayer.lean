import SplitCrossWave
import SplitNodeJet

/-! # One exact axial solution resolves separate spatial offsets -/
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

def layer (n : ℕ) (x : Cell n) : ℝ := if x 0 = 0 then 1 else 0
def spike (n : ℕ) (x : Cell n) : ℝ := layer n x - 1/2
def slice (n : ℕ) := testData (spike n)
def mass (n : ℕ) := 2 * moment (layer n) (sample n TransverseWave.w)

theorem spike_axial (n : ℕ) : Axial (spike n) := by
  intro x y h
  simp only [spike,layer,h]

theorem spike_weight (n : ℕ) : weight (spike n) = layer n := by
  funext x
  simp only [weight,spike,layer]
  split <;> norm_num

theorem mass_pos (hn : 20 ≤ n) : 0 < mass n := by
  have he := (TransverseWave.witness_zero hn).2
  unfold mass moment
  rw [mean_eq]
  refine mul_pos two_pos (mul_pos (inv_pos.mpr (count_pos _)) (sum_pos' ?_ ?_))
  · intro x _
    apply mul_nonneg _ (mul_self_nonneg _)
    exact show 0 ≤ layer n x by unfold layer; split <;> norm_num
  · refine ⟨0,mem_univ _,?_⟩
    simp only [Pi.mul_apply,show layer n 0 = 1 by simp [layer],one_mul]
    exact mul_self_pos.mpr he

theorem sample_layer (hf : Axial f) :
    2 * moment (weight (spike n)*f) (sample n TransverseWave.w) = mass n * f 0 := by
  rw [spike_weight]
  have h : layer n * f = f 0 • layer n := by
    funext x
    simp only [layer,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
    split
    · next he => rw [hf x 0 he,one_mul,mul_one]
    · rw [zero_mul,mul_zero]
  rw [h,moment,smul_mul_assoc,map_smul,smul_eq_mul,mass,moment]
  ring

def modulate (f : Cell n → ℝ) := NodeJet.scalar f 0 * TransverseWave.w

theorem sample_modulate (f : Cell n → ℝ) :
    sample n (modulate f) = f * sample n TransverseWave.w := by
  rw [modulate,show sample n (NodeJet.scalar f 0 * TransverseWave.w) =
    sample n (NodeJet.scalar f 0) * sample n TransverseWave.w from map_mul (gridCoeff n) _ _,
    show sample n (NodeJet.scalar f 0) = f from funext (NodeJet.scalar_value _ _)]

theorem first_layer (hf : Axial f) (o : Near) (ho : Still n (o.steps n)) :
    (directed o (cross (modulate f))).grid n (vary (slice n) Y) = mass n * f 0 := by
  rw [Y,slice,directed_first (spike_axial n) hf (sample_modulate f)
    TransverseWave.w_axis _ ho,sample_layer hf]

theorem second_layer (hf : Axial f) (o : Near) (ho : Still n (o.steps n)) :
    (directed o Y).grid n (vary (slice n) (cross (modulate f))) =
      mass n * f (rot n (o.steps n)) := by
  rw [Y,slice,directed_second (spike_axial n) hf (sample_modulate f)
    TransverseWave.w_axis _ ho,sample_layer (axial_shift hf _)]
  change mass n * f (0 + rot n (o.steps n)) = _
  rw [zero_add]

#print axioms spike_axial
#print axioms spike_weight
#print axioms mass_pos
#print axioms sample_layer
#print axioms sample_modulate
#print axioms first_layer
#print axioms second_layer

end ADM.Split.CrossTest
