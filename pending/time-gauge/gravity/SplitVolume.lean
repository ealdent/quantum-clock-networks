import SplitCovarianceBase
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # A smooth positive volume density and the corresponding lapse weight -/

noncomputable section
namespace ADM.Split.Finite.GNS
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

@[ext] structure Volume where
  val : R
  pos : ∀ x, 0 < eval x val

namespace Volume

variable (ρ : Volume)

private theorem pow_pos_eval (x : Point) : 0 < eval x (ρ.val ^ 11) := by
  rw [map_pow]
  exact pow_pos (ρ.pos x) _

/-- The positive square root of the eleventh power of the density. -/
def weight : R :=
  ⟨fun x => Real.sqrt (eval x (ρ.val ^ 11)),
    (smooth _).sqrt (fun x => (ρ.pow_pos_eval x).ne'),
    fun i x => congrArg Real.sqrt (periodic _ i x)⟩

theorem weight_eval (x : Point) :
    eval x ρ.weight = Real.sqrt ((eval x ρ.val) ^ 11) := by
  rw [← map_pow]
  rfl

theorem weight_pos (x : Point) : 0 < eval x ρ.weight :=
  Real.sqrt_pos.mpr (ρ.pow_pos_eval x)

theorem weight_sq : ρ.weight ^ 2 = ρ.val ^ 11 := by
  apply eval_ext
  intro x
  rw [map_pow]
  exact Real.sq_sqrt (ρ.pow_pos_eval x).le

theorem weight_inv : ∃ u : R, u * ρ.weight = 1 := by
  refine ⟨reciprocal ρ.weight (fun x => (ρ.weight_pos x).ne'), ?_⟩
  rw [mul_comm,mul_reciprocal]

def flat : Volume := ⟨1, fun x => by rw [map_one]; exact zero_lt_one⟩

theorem flat_val : flat.val = 1 := rfl

theorem flat_weight : flat.weight = 1 := by
  apply eval_ext
  intro x
  rw [weight_eval,flat_val,map_one,one_pow,Real.sqrt_one]

variable (φ : Coordinates) (hJ : ∀ x, 0 < eval x φ.J)
  (hσ : ∀ f : R, (∀ x, 0 < eval x f) → ∀ x, 0 < eval x (φ.σ f))

/-- Positive volume densities pick up a Jacobian factor. -/
def pull (φ : Coordinates) (hJ : ∀ x, 0 < eval x φ.J)
    (hσ : ∀ f : R, (∀ x, 0 < eval x f) → ∀ x, 0 < eval x (φ.σ f))
    (ρ : Volume) : Volume where
  val := φ.J * φ.σ ρ.val
  pos x := by
    rw [map_mul]
    exact mul_pos (hJ x) (hσ _ ρ.pos x)

theorem pull_val (ρ : Volume) : (pull φ hJ hσ ρ).val = φ.J * φ.σ ρ.val := rfl

theorem pull_weight_sq (ρ : Volume) :
    (pull φ hJ hσ ρ).weight ^ 2 = φ.J ^ 11 * φ.σ (ρ.weight ^ 2) := by
  rw [weight_sq,pull_val,mul_pow,weight_sq,map_pow]

theorem pull_weight (ρ : Volume) :
    (pull φ hJ hσ ρ).weight = (Volume.mk φ.J hJ).weight * φ.σ ρ.weight := by
  apply eval_ext
  intro x
  have h₀ := (pull φ hJ hσ ρ).weight_pos x
  have h₁ := mul_pos ((Volume.mk φ.J hJ).weight_pos x) (hσ _ ρ.weight_pos x)
  rw [map_mul,← Real.sqrt_sq h₀.le,← Real.sqrt_sq h₁.le,← map_mul,← map_pow,← map_pow,
    pull_weight_sq,mul_pow,weight_sq (Volume.mk φ.J hJ),map_pow φ.σ]

end Volume

#print axioms Volume
#print axioms Volume.ext
#print axioms Volume.weight
#print axioms Volume.weight_eval
#print axioms Volume.weight_pos
#print axioms Volume.weight_sq
#print axioms Volume.weight_inv
#print axioms Volume.flat
#print axioms Volume.flat_val
#print axioms Volume.flat_weight
#print axioms Volume.pull
#print axioms Volume.pull_val
#print axioms Volume.pull_weight_sq
#print axioms Volume.pull_weight

end ADM.Split.Finite.GNS
