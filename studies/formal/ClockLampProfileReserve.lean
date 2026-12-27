import Formal.ClockLampProfileVariation

/-!
Fix a special bin to absorb unused mass. If the requested
nonnegative total is below a common available capacity then
every bin can receive a strictly positive fraction.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampProfile
open Readout Resonance Register Offset Apparatus Grouped

open LampOrder LampOrbit LampLimit LampCut FiniteDial Spectrum Storage
variable {I J A Y : Type} [Fintype I] [Fintype J] [Fintype A] [Fintype Y]

theorem reserve {f u : J → ℝ} {p q η : ℝ} (z : J) (g : ∀ i, 0 ≤ f i)
    (s : ∑ i, f i = q) (l : ∀ i, p ≤ u i) (b : 0 < p) (h : 0 < η)
    (e : q + Fintype.card J*η < p) :
    ∃ w : J → ℝ, (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧
      ∀ i, i ≠ z → w i * u i = f i + η := by
  let w := fun i => (f i+η)/u i
  have t (i : J) : 0 < u i := b.trans_le (l i)
  have d (i : J) : 0 < w i := div_pos (add_pos_of_nonneg_of_pos (g i) h) (t i)
  have m : ∑ i, w i < 1 := by
    apply lt_of_le_of_lt (b:=∑ i, (f i+η)/p)
    · exact sum_le_sum fun i _ =>
        div_le_div_of_nonneg_left (add_nonneg (g i) h.le) b (l i)
    rw [← sum_div,div_lt_iff₀ b,one_mul,sum_add_distrib,s,sum_const,card_univ,nsmul_eq_mul]
    exact e
  refine ⟨fun i => w i + if i=z then 1 - ∑ j, w j else 0,?_,?_,?_⟩
  · intro i
    dsimp only
    split
    · exact add_pos (d i) (sub_pos.mpr m)
    exact add_pos_of_pos_of_nonneg (d i) le_rfl
  · rw [sum_add_distrib]
    simp
  intro i k
  dsimp only
  rw [if_neg k,add_zero]
  exact div_mul_cancel₀ _ (t i).ne'

end ClockNetwork.LampProfile
