import TensorCubicNorm

/-! # Quadratic growth of the spatial Einstein coupling in every polarization -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic
open Filter Set Flow RadialTT
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

open Flow.DeSitter Flow.DeSitter.Torus ADM.Gowdy ADM.Gowdy.Operator.Spectrum
open scoped InnerProductSpace
variable {c k : ℝ}

open TorusSpace LatticeTT EinsteinVertex
open TensorForm (Ray Forward forward_ne)
open LocalHessian (sine phase sine_eval)

namespace Window
theorem component_bound (q : Lattice) (i : I) : |(q i:ℝ)| ≤ LatticeTT.freq q := by
  apply le_of_sq_le_sq _ (show 0 ≤ LatticeTT.freq q from Real.sqrt_nonneg _)
  rw [sq_abs,LatticeTT.freq_sq]
  exact Finset.single_le_sum (f := fun j => (q j:ℝ)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem plane_bound (q : Lattice) {A : Tensor ℝ} (ha : ‖A‖ ≤ 2) :
    ‖plane q A‖ ≤ LatticeTT.freq q * 2 := by
  have hp : 0 ≤ LatticeTT.freq q := Real.sqrt_nonneg _
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  change ‖(q i:ℝ) • A‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul (component_bound q i) ha (norm_nonneg _) hp

theorem factor_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ A B D : Tensor ℝ, ‖A‖ ≤ 2 → ‖B‖ ≤ 2 → ‖D‖ ≤ 2 →
      ∀ (S : ℝ) (p q : Lattice), 0 < S → LatticeTT.freq p ≤ S →
      LatticeTT.freq q ≤ S → |EinsteinVertex.factor A B D p q| ≤ C*S^2 := by
  obtain ⟨C,hC,h⟩ := kernel_bound
  refine ⟨C,hC,fun A B D a b d S p q hs hp hq => ?_⟩
  have aux (r : Lattice) (hr : LatticeTT.freq r ≤ S) (T : Tensor ℝ) (hT : ‖T‖ ≤ 2) :
      ‖S⁻¹ • plane r T‖ ≤ 2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs),inv_mul_le_iff₀ hs]
    exact (plane_bound r hT).trans (by gcongr)
  have e := h A a _ _ (aux p hp B b) (aux q hq D d)
  rw [kernel_mul₂,kernel_mul₃,abs_mul,abs_mul,abs_of_pos (inv_pos.mpr hs),
    inv_mul_le_iff₀ hs,inv_mul_le_iff₀ hs] at e
  exact e.trans_eq (by ring)

#print axioms component_bound
#print axioms plane_bound
#print axioms factor_bound

end Window

end ADM.Quantum.HJ.TensorCubic
