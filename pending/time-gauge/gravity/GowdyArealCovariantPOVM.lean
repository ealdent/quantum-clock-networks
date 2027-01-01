import GowdyArealCovariantDial

/-! # A positive normalized and strongly countably additive time observable -/
noncomputable section
namespace ADM.Gowdy.ArealCovariant
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory ArealHilbert ArealFree ArealEnergy
open ArealMass (M)
open Real
open scoped InnerProductSpace ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open ArealReadout (position position_ae)
open ArealNested
variable [CompleteSpace E]

variable {S : Set ℝ}

def part (σ : Bool) (hS : MeasurableSet S) : Packet E →L[ℂ] Packet E :=
  (ContinuousLinearMap.adjoint (dial σ)).comp ((event hS).comp (dial σ))

def effect (hS : MeasurableSet S) : Packet E →L[ℂ] Packet E :=
  part true hS + part false hS

theorem part_inner (σ : Bool) (hS : MeasurableSet S) (x y : Packet E) :
    ⟪x,part σ hS y⟫_ℂ = ⟪event hS (dial σ x),event hS (dial σ y)⟫_ℂ := by
  change ⟪x,ContinuousLinearMap.adjoint (dial σ) (event hS (dial σ y))⟫_ℂ = _
  rw [ContinuousLinearMap.adjoint_inner_right,event_inner,event_idem]

theorem effect_inner (hS : MeasurableSet S) (x y : Packet E) :
    ⟪x,effect hS y⟫_ℂ =
      ⟪event hS (dial true x),event hS (dial true y)⟫_ℂ +
      ⟪event hS (dial false x),event hS (dial false y)⟫_ℂ := by
  rw [effect,ContinuousLinearMap.add_apply,inner_add_right,part_inner,part_inner]

theorem effect_re (hS : MeasurableSet S) (x : Packet E) :
    (⟪x,effect hS x⟫_ℂ).re =
      ‖event hS (dial true x)‖^2 + ‖event hS (dial false x)‖^2 := by
  rw [effect_inner,Complex.add_re]
  exact congrArg₂ (· + ·) (inner_self_eq_norm_sq (𝕜 := ℂ) _)
    (inner_self_eq_norm_sq (𝕜 := ℂ) _)

theorem effect_positive (hS : MeasurableSet S) (x : Packet E) :
    0 ≤ (⟪x,effect hS x⟫_ℂ).re := by rw [effect_re]; positivity

theorem effect_born (hS : MeasurableSet S) (x : Packet E) :
    probability x S = ENNReal.ofReal (⟪x,effect hS x⟫_ℂ).re := by
  rw [effect_re,probability_apply hS]

theorem effect_univ (x : Packet E) : effect MeasurableSet.univ x = x := by
  apply ext_inner_left ℂ
  intro y
  rw [effect_inner,event_univ,event_univ,event_univ,event_univ,dial_inner]

theorem effect_countable (A : ℕ → Set ℝ) (ha : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Function.onFun Disjoint A)) (x : Packet E) :
    HasSum (fun i => effect (ha i) x) (effect (MeasurableSet.iUnion ha) x) := by
  have h (T : Packet E →L[ℂ] Packet E) (y : Packet E) :
      HasSum (fun i => T (event (ha i) y)) (T (event (MeasurableSet.iUnion ha) y)) :=
    (event_hasSum A ha hd y).map T T.continuous
  have k (σ : Bool) : HasSum (fun i => part σ (ha i) x)
      (part σ (MeasurableSet.iUnion ha) x) :=
    h (ContinuousLinearMap.adjoint (dial σ)) (dial σ x)
  exact (k true).add (k false)

#print axioms part_inner
#print axioms effect_inner
#print axioms effect_re
#print axioms effect_positive
#print axioms effect_born
#print axioms effect_univ
#print axioms effect_countable

end ADM.Gowdy.ArealCovariant
