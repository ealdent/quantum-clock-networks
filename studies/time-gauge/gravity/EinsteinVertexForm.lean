import EinsteinVertexKernel

/-! The integrated cubic and the full coefficient of three labelled
amplitudes. No distinctness or orthogonality is required. -/
noncomputable section
namespace ADM.Quantum.EinsteinVertex
open TorusSpace Filter Finset
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1500000

def gradient (h : Tensor R) : Connection R := fun i => dT chart i h

def ordered (A B C : Tensor R) : ℝ :=
  avg (kernel (half R) A (gradient B) (gradient C))

def cubic (h : Tensor R) : ℝ := ordered h h h

def vertex (A B C : Tensor R) : ℝ :=
  ordered A B C + ordered A C B + ordered B A C +
  ordered B C A + ordered C A B + ordered C B A

theorem gradient_add (A B : Tensor R) :
    gradient (A + B) = gradient A + gradient B := by
  funext i j k
  simp only [gradient,dT,Pi.add_apply,map_add]

theorem gradient_smul (a : ℝ) (A : Tensor R) :
    gradient (a • A) = (algebraMap ℝ R a) • gradient A := by
  funext i j k
  simp only [gradient,dT,Pi.smul_apply,Derivation.map_smul,smul_eq_mul,
    ← Algebra.smul_def]

theorem tensor_cast (a : ℝ) (A : Tensor R) : a • A = (algebraMap ℝ R a) • A := by
  funext i j
  simp only [Pi.smul_apply,smul_eq_mul,← Algebra.smul_def]

theorem ordered_add₁ (A B C D : Tensor R) :
    ordered (A+D) B C = ordered A B C + ordered D B C := by
  rw [ordered,kernel_add₁,map_add]; rfl

theorem ordered_add₂ (A B C D : Tensor R) :
    ordered A (B+D) C = ordered A B C + ordered A D C := by
  rw [ordered,gradient_add,kernel_add₂,map_add]; rfl

theorem ordered_add₃ (A B C D : Tensor R) :
    ordered A B (C+D) = ordered A B C + ordered A B D := by
  rw [ordered,gradient_add,kernel_add₃,map_add]; rfl

theorem ordered_smul (a b c : ℝ) (A B C : Tensor R) :
    ordered (a • A) (b • B) (c • C) = (a*b*c) * ordered A B C := by
  rw [ordered, tensor_cast a, gradient_smul, gradient_smul, kernel_mul₁, kernel_mul₂,
    kernel_mul₃, ← Algebra.smul_def, ← Algebra.smul_def, ← Algebra.smul_def,
    map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, ordered]
  ring

theorem cubic_smul (a : ℝ) (A : Tensor R) : cubic (a • A) = a^3 * cubic A := by
  rw [cubic,ordered_smul,cubic]
  ring

theorem vertex_smul (a b c : ℝ) (A B C : Tensor R) :
    vertex (a • A) (b • B) (c • C) = (a*b*c) * vertex A B C := by
  simp only [vertex,ordered_smul]
  ring

theorem vertex_diag (A : Tensor R) : vertex A A A = 6 * cubic A := by
  unfold vertex cubic
  ring

/-- Mixed finite difference extracts the coefficient of xyz, even with
repeated wavevectors, phases, or polarizations. -/
theorem polarization (A B C : Tensor R) :
    cubic (A+B+C) - cubic (A+B) - cubic (A+C) - cubic (B+C) +
      cubic A + cubic B + cubic C = vertex A B C := by
  simp only [cubic,ordered_add₁,ordered_add₂,ordered_add₃,vertex]
  ring

theorem coefficient (a b c : ℝ) (A B C : Tensor R) :
    cubic (a • A + b • B + c • C) - cubic (a • A + b • B) -
      cubic (a • A + c • C) - cubic (b • B + c • C) + cubic (a • A) +
      cubic (b • B) + cubic (c • C) = (a*b*c) * vertex A B C := by
  rw [polarization, vertex_smul]

#print axioms cubic_smul
#print axioms vertex_smul
#print axioms vertex_diag
#print axioms coefficient
end ADM.Quantum.EinsteinVertex
