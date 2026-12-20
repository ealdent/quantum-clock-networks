import Formal.ClockAbstainZero
import Formal.ClockEpochActive

/-!
For a pure input every populated pair saturates the
positivity inequality. Sensitivity at the chosen delay
therefore suffices for conclusive reports.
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

variable {v : Z → ℂ}

theorem state (b : weight v = 1) : State (ray v) :=
  ⟨ray_psd _,by rw [trace_ray,b,Complex.ofReal_one]⟩

omit [Fintype Z] in
theorem population_ray (v : Z → ℂ) (i : Z) : pop (ray v) i = ‖v i‖^2 := by
  simp only [Frozen.pop,ray,Matrix.vecMulVec_apply,Pi.star_apply,Complex.star_def,
    Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_re]

omit [Fintype Z] in
theorem saturates (v : Z → ℂ) (i j : Z) :
    ‖ray v i j‖^2 = pop (ray v) i * pop (ray v) j := by
  rw [population_ray,population_ray]
  simp [ray,Matrix.vecMulVec_apply,mul_pow]

theorem pure (b : weight v = 1) (F : Z → ℝ) (s : ℝ) :
    0 < rate F (ray v) s ↔ 0 < contrast F (ray v) s := by
  rw [positive (state b),Epoch.active]
  exact ⟨by rintro ⟨i,j,g,_,p⟩; exact ⟨i,j,g,p⟩,
    by rintro ⟨i,j,g,p⟩;exact ⟨i,j,g,saturates _ _ _,p⟩⟩

theorem sum_ray (v : Z → ℂ) (F : Z → ℝ) (s : ℝ) :
    rate F (ray v) s =
      ∑ x : Z × Z, ‖v x.1‖^2 * ‖v x.2‖^2 * (1-|cos (angle F s x.1 x.2)|) := by
  refine sum_congr rfl fun x _ => ?_
  have u : strength (ray v) x = population (ray v) x := saturates v _ _
  rw [formula,if_pos u,population,population_ray,population_ray]

end ClockNetwork.Abstain
