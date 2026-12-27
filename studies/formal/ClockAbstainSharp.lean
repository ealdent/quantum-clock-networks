import Formal.ClockAbstainMoment

/-!
A single sharp energy sector with two equally populated
levels realizes the global ceiling. At a quarter turn the
ordinary decision wins with probability three quarters
and the exact detector can report half of all attempts.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Abstain
open Readout Resonance Register Offset Apparatus Grouped

open ExchangeRead BinaryStates BinarySign EnergyShell Selection Witness Real
open Frozen (pop)
open scoped ComplexConjugate
variable {X Y Z J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
variable {H F : Z → ℝ} {t s : ℝ} {f : Bool} {ρ σ : Mat Z}
variable {i j : Z} {T : Operator Z} {U : Bool → Operator Z}
variable {M : Operator (Z × Z)} {V : Bool → Operator (Z × Z)} {x y : Z × Z}

def plus (_ : Bool) : ℂ := (Real.sqrt 2:ℂ)/2
def level (b : Bool) : ℝ := if b then 1 else 0

theorem balanced (i : Bool) : ‖plus i‖^2 = 1/2 := by
  rw [plus,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),
    Complex.norm_ofNat,div_pow,Real.sq_sqrt (by norm_num)]
  norm_num

theorem normalized : weight plus = 1 := by
  simp only [weight,Fintype.sum_bool,Complex.normSq_eq_norm_sq,balanced]
  norm_num

theorem sharp : rate level (ray plus) (π/2) = 1/2 := by
  rw [sum_ray]
  simp [Fintype.sum_prod_type,balanced,angle,level]
  norm_num

theorem forced : ExchangeRead.contrast level (ray plus) (π/2) = 1/2 := by
  simp [ExchangeRead.contrast,ExchangeRead.signal,Fintype.sum_prod_type,
    saturates,population_ray,balanced,angle,level]
  norm_num

theorem example_state : State (ray plus) ∧
    ExchangeRead.Stationary (fun _ => 0) (ray plus) ∧
    rate level (ray plus) (π/2) = 1/2 ∧
    ∀ t f, win (reader (fun _ => 0) level (π/2)) level (ray plus) t (π/2) f = 3/4 := by
  have h := state normalized
  have b : ExchangeRead.Stationary (fun _ => 0) (ray plus) := fun _ _ _ => rfl
  refine ⟨h,b,sharp,fun t f => ?_⟩
  rw [ExchangeRead.success h b,forced]
  norm_num

end ClockNetwork.Abstain
