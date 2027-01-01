import LieCompressDual
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! # A positive Gram matrix arbitrarily close to the tracial channel -/
noncomputable section
namespace ADM.Quantum.LieCompress
open Matrix
open scoped BigOperators Matrix ComplexConjugate
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 2500

open Filter
open scoped Topology MatrixOrder Matrix.Norms.L2Operator

variable {I E : Type} [Fintype I] [DecidableEq I]

theorem gram_small {R : Mat I} (hR : R.IsHermitian) {q : ℝ} (hq : ‖R‖ ≤ q) :
    ∃ G : Mat I, Gᴴ * G = q • (1 : Mat I) + R := by
  letI : CStarAlgebra (Mat I) := {}
  have ha : IsSelfAdjoint R := hR
  have hh := ha.neg_algebraMap_norm_le_self
  rw [Algebra.algebraMap_eq_smul_one] at hh
  have hu : ‖R‖ • (1 : Mat I) ≤ q • (1 : Mat I) :=
    smul_le_smul_of_nonneg_right hq zero_le_one
  have hp : 0 ≤ q • (1 : Mat I) + R :=
    neg_le_iff_add_nonneg'.mp ((neg_le_neg hu).trans hh)
  obtain ⟨G,hG⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp
  exact ⟨G,hG.symm⟩

def mass (I : Type) [Fintype I] : ℝ := (Fintype.card I:ℝ)⁻¹

omit [DecidableEq I] in
theorem mass_pos (I : Type) [Fintype I] [Nonempty I] : 0 < mass I :=
  inv_pos.mpr (by exact_mod_cast Fintype.card_pos)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def perturb (d : ℕ) (F : List ι → Mat E) (x : ℝ) :=
  hermitize (dual d (shrink F x))

theorem perturb_continuous (d : ℕ) (F : List ι → Mat E) :
    Continuous (perturb d F) := by
  have h : Continuous (fun x : ℝ => dual d (shrink F x)) := by
    apply continuous_matrix
    intro u v
    simp only [dual,of_apply,shrink,smul_apply]
    split
    · apply continuous_finset_sum
      intro w _
      exact continuous_const.mul ((continuous_id.pow _).smul continuous_const)
    · exact continuous_const
  exact continuous_const.smul (h.add h.matrix_conjTranspose)

theorem perturb_zero (d : ℕ) {F : List ι → Mat E} (hF : RealData F) :
    perturb d F 0 = 0 := by
  have hu : shrink F 0 = 0 := by
    funext w
    cases w <;> simp [shrink,hF.empty]
  have hd : dual d (0 : List ι → Mat E) = 0 := by
    ext u v
    simp [dual]
  simp [perturb,hu,hd,hermitize]

theorem gram_eventually [Fintype E] [DecidableEq E] (d : ℕ) {F : List ι → Mat E} (hF : RealData F) :
    ∀ᶠ x : ℝ in 𝓝 0, ∃ G : Mat (Tree ι d × E),
      Gᴴ * G = mass (Tree ι d) • (1 : Mat (Tree ι d × E)) + perturb d F x := by
  have h := (perturb_continuous d F).norm.tendsto 0
  rw [perturb_zero d hF,norm_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (mass_pos (Tree ι d)))] with x hx
  exact gram_small (hermitize_hermitian _) hx.le

#print axioms gram_small
#print axioms mass
#print axioms mass_pos
#print axioms perturb
#print axioms perturb_continuous
#print axioms perturb_zero
#print axioms gram_eventually
end ADM.Quantum.LieCompress
