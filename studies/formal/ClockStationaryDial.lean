import Formal.ClockStationaryFlow

/-!
Each time label specifies a separate yes/no test on the marker.
Its probability is 1/N for a normalized encoded input. Distinct
labels need not be orthogonal outcomes of a common measurement.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Stationary
open Readout Resonance Register Offset Apparatus Grouped

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]
variable {H P : Operator X}
variable {K F M : Operator X} {E : I → ℝ} (B : Bands K E)

open scoped ComplexConjugate
variable (a b τ : ℝ)
def dial (E : I → ℝ) (a b τ : ℝ) (i : I) :=
  amp (Fintype.card I) * rotation (b+a*E i) τ

theorem dial_unit [Nonempty I] : weight (dial E a b τ) = 1 := by
  have e (x : ℝ) : Complex.normSq (rotation x τ) = 1 := by
    apply Complex.ofReal_injective
    rw [← Complex.mul_conj,rotation_unit,Complex.ofReal_one]
  simp only [weight,dial,map_mul,amp_unit,e,mul_one,sum_const,card_univ,nsmul_eq_mul]
  exact mul_one_div_cancel (by positivity)

theorem relative (u : X → ℂ) :
    condition (dial E a b τ) (mark B u) = amp (Fintype.card I) • flow B a b τ u := by
  funext x
  simp only [condition,LinearMap.coe_mk,AddHom.coe_mk,dot,dial,map_mul,amp_real,flip_time,
    entry,flow,LinearMap.sum_apply,LinearMap.smul_apply,sum_apply,
    Pi.smul_apply,smul_eq_mul,mul_sum,mul_assoc]

theorem click (s : SymmetricOp K) (u : X → ℂ) :
    weight (condition (dial E a b τ) (mark B u)) = (1/Fintype.card I:ℝ)*weight u := by
  rw [relative B,smul_mass,amp_unit,constant_weight B a b s]

end ClockNetwork.Stationary
