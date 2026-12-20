import Formal.ClockLampOrderEffect
import Formal.ClockLampOrderSchedule

/-!
A common energy offset contributes only a global phase.
Orthogonality of the 28 bands controls the entire system at once,
without a dimension or degeneracy factor.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampOrder
open Readout Resonance Register Offset Apparatus Grouped

open LampLimit LampFrame LampOrbit FiniteDial Spectrum Arithmetic Storage Density
open scoped ComplexConjugate
open Stationary Selection Reservoir
variable {X : Type} [Fintype X] {K M : Operator X} {u v : X → ℂ} {ε a : ℝ}
variable (B : Bands K levels) (s : SymmetricOp K)
include s
omit s in

theorem offset_free (a b t : ℝ) (u : X → ℂ) (M : Operator X) :
    mean M (Stationary.flow B a b t u) = mean M (Stationary.flow B a 0 t u) := by
  have j : Stationary.flow B a b t u =
      rotation (-b) t • Stationary.flow B a 0 t u := by
    simp only [Stationary.flow,LinearMap.sum_apply,LinearMap.smul_apply,zero_add,
      neg_add,Density.add,Finset.smul_sum,smul_smul]
  rw [j,mean,map_smul,dot_scale_l,dot_scale_r,← mul_assoc,mul_comm (conj _),
    rotation_unit,one_mul]
  rfl

theorem displacement {t w : ℝ} (h : weight u = 1) (g : ∀ i,
    ‖LampLimit.dial levels a t i - LampLimit.dial levels a w i‖ < ε) :
    weight (Stationary.flow B a 0 t u - Stationary.flow B a 0 w u) ≤ ε^2 := by
  rw [← Grouped.mass B]
  calc
    _ ≤ ∑ i, ε^2 * weight (B.part i u) := by
      refine sum_le_sum fun i _ => ?_
      rw [map_sub,on_band B _ _ s,on_band B _ _ s,zero_add,← sub_smul,smul_mass,
        Complex.normSq_eq_norm_sq]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (g i).le 2) (weight_nn _)
    _ = ε^2 := by rw [← mul_sum,Grouped.mass,h,mul_one]

theorem conditional (f : Effect M) {t w : ℝ} (b : ℝ) (h : weight u = 1) (e : 0 < ε)
    (g : ∀ i, ‖LampLimit.dial levels a t i - LampLimit.dial levels a w i‖ < ε) :
    |mean M (Stationary.flow B a b t u) - mean M (Stationary.flow B a b w u)| ≤ ε := by
  rw [offset_free,offset_free B a b w]
  apply test f _ _ e.le (displacement B s h g) <;> rw [constant_weight B _ _ s,h]

end ClockNetwork.LampOrder
