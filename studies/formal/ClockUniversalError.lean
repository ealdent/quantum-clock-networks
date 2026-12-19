import Formal.ClockUniversalResidual

/-!
If the commutator at one extra law has operator norm
at most ε, the product of coupling, link amplitude and
probability contrast is at most ε.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Universal
open Readout Resonance Register Offset

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Apparatus Witness
variable (d2 : 2 ≤ d) (L : Model d X Y) (T : Operator (Space d X × Y))
variable (t : Sharp L T) (e : Effect T) (φ ψ : Source d)
variable (h : weight φ = 1) (k : weight ψ = 1)
variable (r : Y → ℂ) (hr : weight r = 1) (ε : ℝ) (b : 0 ≤ ε)
def outcome (p : Choice d) := mean T (product (sharpState L p) r)

include hr in
theorem column_unit (p : Choice d) : weight (col L p start r) = 1 := by
  rw [col,mass_product,hr,mul_one]
  apply Complex.ofReal_injective
  rw [← dot_self,pair_cell,if_pos ⟨rfl,rfl,Or.inl rfl⟩,Complex.ofReal_one]

include d2 t e h k hr b in
theorem weighted_contrast (f : Witness.BoundedBy (defect L T φ ψ) (ε^2)) (p q : Choice d) :
    |L.a| * ‖link true p q φ + link false p q ψ‖ *
      |outcome L T r p - outcome L T r q| ≤ ε := by
  by_cases g : p=q
  · simpa [g] using b
  let u := col L p start r
  let v := col L q start r
  have d0 := (Readout.cauchy u (defect L T φ ψ v)).trans
    (mul_le_mul_of_nonneg_left (f v) (weight_nn u))
  unfold u v at d0
  rw [column_unit L r hr,column_unit L r hr,one_mul,mul_one,
    residual_entry d2 L T t e φ ψ h k p q g r,Complex.normSq_eq_norm_sq,norm_mul,norm_mul,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs] at d0
  rw [outcome,outcome,history_mean d2 L T t,history_mean d2 L T t]
  exact le_of_sq_le_sq d0 b

end ClockNetwork.Universal
