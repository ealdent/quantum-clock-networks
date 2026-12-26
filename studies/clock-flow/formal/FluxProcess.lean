import ClockFlow.FluxPositive
import Mathlib.Analysis.Matrix.Order

/-! Choi matrices use input then output indices. A positive one
gives an actual finite Kraus sum on all input matrices. -/
noncomputable section
namespace ClockFlow.Flux
open Matrix Finset
open scoped ComplexOrder MatrixOrder ComplexConjugate
variable {I : Type*} [Fintype I]

abbrev Double (I : Type*) := Obs (I × I)
def act (D : Double I) : Obs I →ₗ[ℝ] Obs I where
  toFun M := Matrix.of fun i j => ∑ a, ∑ b, D (a,i) (b,j) * M a b
  map_add' M N := by ext i j : 1; simp [mul_add,sum_add_distrib]
  map_smul' c M := by
    ext i j : 1
    simp only [of_apply,smul_apply,RingHom.id_apply,Complex.real_smul,mul_sum]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    ring

def Physical (Φ : Obs I →ₗ[ℝ] Obs I) : Prop :=
  (∀ M, trace (Φ M) = trace M) ∧
  ∃ K : I × I → Obs I, ∀ M, Φ M = ∑ k, K k * M * (K k)ᴴ

theorem gram_factor {J : Type*} [Fintype J] {D : Obs J} (h : D.PosSemidef) :
    ∃ G : Obs J, ∀ i j, D i j = ∑ k, G k i * conj (G k j) := by
  classical
  obtain ⟨L,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  refine ⟨Matrix.of (fun i j => conj (L i j)), ?_⟩
  intro i j
  simp [Matrix.star_eq_conjTranspose,Matrix.mul_apply]

theorem physical {D : Double I} (h : D.PosSemidef)
    (tp : ∀ M, trace (act D M) = trace M) : Physical (act D) := by
  obtain ⟨G,z⟩ := gram_factor h
  let K (k : I × I) : Obs I := Matrix.of (fun i a => G k (a,i))
  refine ⟨tp,K,?_⟩
  intro M
  ext i j : 1
  change (∑ a, ∑ b, D (a,i) (b,j) * M a b) = _
  simp only [z,sum_mul,Matrix.sum_apply,Matrix.mul_apply,conjTranspose_apply,K,of_apply]
  rw [sum_comm (f := fun k b => ∑ a, G k (a,i) * M a b * star (G k (b,j)))]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro a _
  rw [starRingEnd_apply]
  ring

end ClockFlow.Flux
