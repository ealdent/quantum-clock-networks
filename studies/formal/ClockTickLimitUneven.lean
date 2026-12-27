import Formal.ClockTickLimitRow

/-!
A three-level state with purity-to-diagonal ratio two but no perfectly readable pair of phase settings. Its largest population is two thirds.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.TickLimit
open Readout Resonance Register Offset Apparatus Grouped

open Real EnergyShell BinaryStates BinaryPurity Selection Witness
open QuadraticLadder (diagonalMass)
open BinarySign (mat op)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {Z I : Type} [Fintype Z] [Fintype I] {ρ σ : Mat Z} {U : I → Mat Z}
variable {A B : Mat Z} {H F : Z → ℝ} {s t : ℝ} {m d r : ℕ} {i j : I} {x y : Z}
variable {T : Operator Z} {M : I → Operator Z}


def uneven (i : Fin 3) : ℂ := (√(if i = 0 then (2:ℝ)/3 else 1/6) : ℝ)

theorem law (i : Fin 3) : ‖uneven i‖^2 = if i = 0 then (2:ℝ)/3 else 1/6 := by
  rw [uneven,Complex.norm_real,Real.norm_eq_abs,sq_abs,sq_sqrt]
  split <;> norm_num

theorem normalized : weight uneven = 1 := by
  simp only [weight,Complex.normSq_eq_norm_sq,law,Fin.sum_univ_three]
  norm_num [show (2 : Fin 3) ≠ 0 by decide]

theorem ratio :
    State (ray uneven) ∧ purity (ray uneven) = 1 ∧ diagonalMass (ray uneven) = 1/2 := by
  refine ⟨⟨ray_psd _,by rw [trace_ray,normalized,Complex.ofReal_one]⟩,
    ray_purity _ normalized,?_⟩
  have b (i : Fin 3) : ‖ray uneven i i‖ = ‖uneven i‖^2 := by
    simp [ray,Matrix.vecMulVec_apply,sq]
  simp only [diagonalMass,b,law,Fin.sum_univ_three]
  norm_num [show (2 : Fin 3) ≠ 0 by decide]

theorem impossible (z : Fin 2 → Fin 3 → ℂ) (u : ∀ i, UnitPhases (z i)) :
    ¬∃ M, Reads M (fun i => rotate (z i) (ray uneven)) := by
  rintro ⟨M,g⟩
  have a := population (by simp) uneven normalized z u g 0
  norm_num [law] at a

theorem strict (F : Fin 3 → ℝ) (s : ℝ) :
    (1+ExchangeRead.contrast F (ray uneven) s)/2 < 3/4 := by
  obtain ⟨h,t,q⟩ := ratio
  have v : purity (ray uneven) ≤ (2:ℕ)*diagonalMass (ray uneven) := by norm_num [t,q]
  have k := ExchangeLimit.finite h F s (by decide : 0 < 2) v
  have a : ExchangeRead.Stationary (fun _ => 0) (ray uneven) := fun _ _ _ => rfl
  have w := (clock h a F s (by decide : 0 < 2) v).1
  have l := lt_of_le_of_ne k (mt w.mp
    (impossible (fun i => ExchangeRead.phase F (2*i.val*s)) (fun _ _ => ToneRead.unit _)))
  have c : PhaseCircle.constant 2 = 1/2 := by
    norm_num [PhaseCircle.constant,PhaseCircle.half,cot_eq_cos_div_sin,cos_pi_div_four,
      sin_pi_div_four]
  rw [t,c] at l
  linarith

end ClockNetwork.TickLimit
