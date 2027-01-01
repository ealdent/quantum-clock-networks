import EinsteinVertexFourier
import EinsteinVertexModes

/-! Exact angular factors of the normalized 3–4–5 family. -/
noncomputable section
namespace ADM.Quantum.EinsteinVertex
open TorusSpace Filter Finset
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1500000

open LatticeTT

@[local simp] private theorem entry_last {α : Type} (a : α) (b : Fin 2 → α) :
    Matrix.vecCons a b (2:I) = b 1 := rfl

theorem factor₁₂₃ :
    kernel (1/2 : ℝ) A₁ (plane (k₂ 1) A₂) (plane (k₃ 1) A₃) = -8 := by
  norm_num [kernel, contract_eq, first, cross, squareJet, raised, act, delta, plane,
    A₁,A₂,A₃,k₂,k₃,Fin.sum_univ_three]

theorem factor₁₃₂ :
    kernel (1/2 : ℝ) A₁ (plane (k₃ 1) A₃) (plane (k₂ 1) A₂) = -8 := by
  norm_num [kernel, contract_eq, first, cross, squareJet, raised, act, delta, plane,
    A₁,A₂,A₃,k₃,k₂,Fin.sum_univ_three]

theorem factor₂₁₃ :
    kernel (1/2 : ℝ) A₂ (plane (k₁ 1) A₁) (plane (k₃ 1) A₃) = -9/2 := by
  norm_num [kernel, contract_eq, first, cross, squareJet, raised, act, delta, plane,
    A₁,A₂,A₃,k₁,k₃,Fin.sum_univ_three]

theorem factor₂₃₁ :
    kernel (1/2 : ℝ) A₂ (plane (k₃ 1) A₃) (plane (k₁ 1) A₁) = -9/2 := by
  norm_num [kernel, contract_eq, first, cross, squareJet, raised, act, delta, plane,
    A₁,A₂,A₃,k₃,k₁,Fin.sum_univ_three]

theorem factor₃₁₂ :
    kernel (1/2 : ℝ) A₃ (plane (k₁ 1) A₁) (plane (k₂ 1) A₂) = -36/25 := by
  norm_num [kernel, contract_eq, first, cross, squareJet, raised, act, delta, plane,
    A₁,A₂,A₃,k₁,k₂,Fin.sum_univ_three]

theorem factor₃₂₁ :
    kernel (1/2 : ℝ) A₃ (plane (k₂ 1) A₂) (plane (k₁ 1) A₁) = -36/25 := by
  norm_num [kernel, contract_eq, first, cross, squareJet, raised, act, delta, plane,
    A₁,A₂,A₃,k₂,k₁,Fin.sum_univ_three]

theorem angular_triangle :
    angular (k₁ 1) (k₂ 1) (k₃ 1) A₁ A₂ A₃ = -697/25 := by
  simp only [angular,factor,factor₁₂₃,factor₁₃₂,factor₂₁₃,factor₂₃₁,factor₃₁₂,factor₃₂₁]
  norm_num

#print axioms angular_triangle
#print axioms factor₁₂₃
#print axioms factor₁₃₂
#print axioms factor₂₁₃
#print axioms factor₂₃₁
#print axioms factor₃₁₂
#print axioms factor₃₂₁
end ADM.Quantum.EinsteinVertex
