import EinsteinVertexNumbers

/-! A nonzero Einstein vertex of three normalized transverse-traceless
waves, and its exact law under common dilation of the momenta. -/
noncomputable section
namespace ADM.Quantum.EinsteinVertex
open TorusSpace Filter Finset
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1500000

open LatticeTT

theorem k₁_scale (n : ℕ) : k₁ n = n • k₁ 1 := by
  funext i
  fin_cases i <;> simp [k₁,mul_comm]

theorem k₂_scale (n : ℕ) : k₂ n = n • k₂ 1 := by
  funext i
  fin_cases i <;> simp [k₂,mul_comm]

theorem k₃_scale (n : ℕ) : k₃ n = n • k₃ 1 := by
  funext i
  fin_cases i <;> simp [k₃,mul_comm]

theorem angular_scale (n : ℕ) :
    angular (k₁ n) (k₂ n) (k₃ n) A₁ A₂ A₃ = (-697/25) * (n:ℝ)^2 := by
  rw [k₁_scale,k₂_scale,k₃_scale,angular_nsmul,angular_triangle,mul_comm]

theorem vertex_phase {n : ℕ} (hn : 0 < n) (a b c : ℝ) :
    vertex (tensor (k₁ n) A₁ a) (tensor (k₂ n) A₂ b) (tensor (k₃ n) A₃ c) =
      (-697/100) * (n:ℝ)^2 * Real.sin (a+b+c) := by
  rw [vertex_closed (triangle n) (ne₁ hn) (ne₂ hn) (ne₃ hn),angular_scale]
  ring

theorem vertex_triangle {n : ℕ} (hn : 0 < n) :
    vertex (wave₁ n) (wave₂ n) (wave₃ n) = 697/100 * (n:ℝ)^2 := by
  rw [wave₁,wave₂,wave₃,vertex_phase hn,Real.sin_add_pi_div_two,add_halves,Real.cos_pi]
  ring

theorem vertex_positive {n : ℕ} (hn : 0 < n) :
    0 < vertex (wave₁ n) (wave₂ n) (wave₃ n) := by
  rw [vertex_triangle hn]
  positivity

theorem vertex_amplitude {n : ℕ} (hn : 0 < n) (a b c : ℝ) :
    vertex (a • wave₁ n) (b • wave₂ n) (c • wave₃ n) = a*b*c * (697/100 * (n:ℝ)^2) := by
  rw [vertex_smul,vertex_triangle hn]

#print axioms angular_scale
#print axioms vertex_phase
#print axioms vertex_triangle
#print axioms vertex_positive
#print axioms vertex_amplitude
end ADM.Quantum.EinsteinVertex
