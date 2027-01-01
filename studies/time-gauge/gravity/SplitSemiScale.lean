import SplitSemiScaleWord
import SplitSemiScaleSupport
import SplitRepeatVacuum

/-! # Exact fluctuation powers in the zero-background ADM normal -/
noncomputable section
namespace ADM.Split.Semi
open SplitLimit SplitWick TorusSpace SplitADM Finset
open scoped BigOperators
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

variable {n : ℕ} {A : Type} [Ring A] [Algebra ℂ A]

theorem wick_smeared_add (G : Family (Addr n Slot) A) (f : R) (a b : E) :
    (grid n (.mul (.coeff f) (.add a b))).wick G =
    (grid n (.mul (.coeff f) a)).wick G + (grid n (.mul (.coeff f) b)).wick G := by
  rw [← Block.wick_plus]
  apply Repeat.wick_ext
  intro x
  simp only [grid, Block.eval_scale, Block.eval_collect, expand, Block.eval_prod,
    Block.eval_plus, mul_add, Finset.sum_add_distrib]

theorem kinetic_scale (G : Family (Addr n Slot) A) (d : ℝ) (f : R) :
    (grid n (.mul (.coeff f) kinetic)).wick (displaced G 0 d) =
    (d : ℂ)^10 • (grid n (.mul (.coeff f) kinetic)).wick G :=
  displaced_zero_wick G d (smeared_length f (kinetic_length n))

theorem potential_scale (G : Family (Addr n Slot) A) (d : ℝ) (f : R) :
    (grid n (.mul (.coeff f) potential)).wick (displaced G 0 d) =
    (d : ℂ)^8 • (grid n (.mul (.coeff f) potential)).wick G :=
  displaced_zero_wick G d (smeared_length f (potential_length n))

theorem normal_scale_family (G : Family (Addr n Slot) A) (d : ℝ) (f : R) :
    (grid n (normal f)).wick (displaced G 0 d) =
    (d : ℂ)^10 • (grid n (.mul (.coeff f) kinetic)).wick G +
    (d : ℂ)^8 • (grid n (.mul (.coeff f) potential)).wick G := by
  rw [normal, wick_smeared_add, kinetic_scale, potential_scale]

/-- Exact on the full algebraic Fock core at every grid size and every real amplitude. -/
theorem normal_scale (n : ℕ) (d : ℝ) (f : R) :
    (grid n (normal f)).wick (displaced (Repeat.Fock n) 0 d) =
    (d : ℂ)^10 • (grid n (.mul (.coeff f) kinetic)).wick (Repeat.Fock n) +
    (d : ℂ)^8 • (grid n (.mul (.coeff f) potential)).wick (Repeat.Fock n) :=
  normal_scale_family (Repeat.Fock n) d f

theorem normal_scale_action (j : ℕ) (d : ℝ) (f : R) :
    (grid (W.index j) (normal f)).wick (displaced (Repeat.Fock (W.index j)) 0 d) =
    (d : ℂ)^10 • W.action (.mul (.coeff f) kinetic) j +
    (d : ℂ)^8 • W.action (.mul (.coeff f) potential) j :=
  normal_scale (W.index j) d f

#print axioms wick_smeared_add
#print axioms kinetic_scale
#print axioms potential_scale
#print axioms normal_scale_family
#print axioms normal_scale
#print axioms normal_scale_action

end ADM.Split.Semi
