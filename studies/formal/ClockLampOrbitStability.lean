import Formal.ClockLampOrbitCombine

/-!
A uniform bound for the change in the score when the phases
of a single row move. No choice of a decoder is needed.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampOrbit
open Readout Resonance Register Offset Apparatus Grouped

open LampLimit LampFrame PhaseCode FiniteDial Spectrum Arithmetic Storage Density
open scoped ComplexConjugate
open Onset Past
variable {A B : Type} [Fintype A] [Fintype B] {a ε z : ℝ} {p : Pattern A (Fin 28)} {r : A → ℝ}
variable (u v : Fin 5 → ℂ)

def cost := (∑ i, ‖u i‖)

theorem amplitude (x : Fin 5 → ℂ) (h : ∀ i, ‖x i‖ = 1) :
    ‖pulse u x‖ ≤ cost u := by
  apply (norm_sum_le _ _).trans
  simp only [norm_mul,h,mul_one,cost,le_refl]

theorem shift {x y : Fin 5 → ℂ} (h : ∀ i, ‖x i - y i‖ < ε) :
    ‖pulse u x - pulse u y‖ ≤ cost u * ε := by
  rw [pulse,pulse,← sum_sub_distrib,cost,sum_mul]
  apply (norm_sum_le _ _).trans
  exact sum_le_sum fun i _ => by
    rw [← mul_sub,norm_mul]
    exact mul_le_mul_of_nonneg_left (h i).le (norm_nonneg _)

theorem stable {x y : Fin 5 → ℂ} (f : ∀ i, ‖x i‖ = 1) (g : ∀ i, ‖y i‖ = 1)
    (h : ∀ i, ‖x i - y i‖ < ε) :
    |Complex.normSq (pulse u x) - Complex.normSq (pulse u y)| ≤ 2*ε*cost u ^ 2 := by
  have l := (norm_add_le _ _).trans (add_le_add (amplitude u x f) (amplitude u y g))
  exact (LampLimit.intensity _ _).trans ((mul_le_mul l (shift u h) (norm_nonneg _)
    ((norm_nonneg _).trans l)).trans_eq (by ring))

theorem loss {x y : Fin 28 → ℂ} (f : ∀ i, ‖x i‖ = 1) (g : ∀ i, ‖y i‖ = 1)
    (h : ∀ i, ‖x i-y i‖ < ε) :
    signal u v y ≤ signal u v x + ε*(cost u ^ 2 + cost v ^ 2) := by
  have j (w : Fin 5 → ℂ) := abs_le.mp (stable w (x:=part x) (y:=part y)
    (fun i => f _) (fun i => g _) (fun i => h _))
  have t := abs_le.mp (le_refl |LampFrame.contrast u v (part x)|)
  unfold LampOrbit.signal
  rw [div_le_iff₀ (by norm_num),abs_le]
  unfold LampFrame.contrast at t ⊢
  constructor <;> linarith [j u,j v]

end ClockNetwork.LampOrbit
