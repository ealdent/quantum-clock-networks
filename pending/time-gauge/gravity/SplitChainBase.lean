import SplitTransportBase
import SplitAxialDataGrid

/-! A common affine momentum variation of the two flat normal stencils. -/
noncomputable section
namespace ADM.Split.Chain
open SplitLimit TorusSpace Finset SplitADM Repeat
open AxialData (general data transverse solve)
open Transport (Stencil drift)
open scoped BigOperators
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000

variable {n : ℕ} {B : Stencil n}

private theorem tensor_line (hB : B 1 = 0) (v a : Cell n → ℝ) (x : Cell n)
    (t : ℝ) (i j : I) :
    AxialData.tensor 1 (v x) (a x) 0 i j +
      t * B (fun y => AxialData.tensor 1 (v y) (a y) 0 i j) x =
    AxialData.tensor 1 (v x + t * B v x) (a x + t * B a x) 0 i j := by
  have ho : B (fun _ => 1) = 0 := hB
  have hz : B (fun _ => 0) = 0 := map_zero B
  have hp : B (fun y => half ℝ * v y + a y) = half ℝ • B v + B a := by
    change B (half ℝ • v + a) = _
    rw [map_add, map_smul]
  have hm : B (fun y => half ℝ * v y - a y) = half ℝ • B v - B a := by
    change B (half ℝ • v - a) = _
    rw [map_sub, map_smul]
  fin_cases i <;> fin_cases j <;>
    simp [AxialData.tensor, ho, hz, hp, hm] <;> ring

theorem general_line (hB : B 1 = 0) (v a : Cell n → ℝ) (t : ℝ) :
    line (general 1 v a 0 1) (drift B (general 1 v a 0 1)) t =
      general 1 (v + t • B v) (a + t • B a) 0 1 := by
  funext b
  obtain ⟨x, ⟨i, j⟩, b⟩ := b
  cases b
  · simp only [line, Transport.drift_metric, mul_zero, add_zero]
    rfl
  · simp only [line, Transport.drift_momentum, AxialData.momentumAt_general, one_smul]
    simp only [general, ↓reduceIte, one_mul, Pi.zero_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    exact tensor_line hB v a x t i j

theorem transverse_map (hB : B 1 = 0) (a : Cell n → ℝ) :
    B (transverse 1 a 0) = (2 : ℝ) • B (a * a) := by
  have h : transverse 1 a 0 = (1/2 : ℝ) • (1 : Cell n → ℝ) + (2 : ℝ) • (a * a) := by
    funext x
    simp [transverse, solve, sq]
  rw [h, map_add, map_smul, hB, smul_zero, zero_add, map_smul]

theorem data_line (hB : B 1 = 0) (a : Cell n → ℝ) (t : ℝ) :
    line (data 1 a 0 1) (drift B (data 1 a 0 1)) t =
      general 1 (transverse 1 a 0 + t • ((2 : ℝ) • B (a * a))) (a + t • B a) 0 1 := by
  rw [data, general_line hB, transverse_map hB]

#print axioms general_line
#print axioms transverse_map
#print axioms data_line

end ADM.Split.Chain
