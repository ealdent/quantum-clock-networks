import Formal.ClockIntervenePrepared

/-! Reach the curved product boundary by splitting each coherence
evenly between the two pair sources. -/
noncomputable section
namespace ClockNetwork.Intervene.PairTest
open Sector Complex Finset
open scoped ComplexConjugate

def productBox (z w : ℂ) :=
  tensor (source2 (lead z) (lead w)) (source2 (mag z) (mag w))

theorem product_example {z w : ℂ} (p : productRegion z w) :
    State (productBox z w) ∧ Independent (productBox z w) ∧ Balanced (productBox z w) ∧
    signal (productBox z w) low = z ∧ signal (productBox z w) up = w := by
  have a : State (source2 (lead z) (lead w)) := source_state (by
    rwa [diamond,norm_lead,norm_lead])
  have b : State (source2 (mag z) (mag w)) := source_state (by
    rwa [diamond,norm_mag,norm_mag])
  have k (x y : ℂ) : source2 x y low high = x ∧ source2 x y up down = y :=
    built_entries (p := low) (q := high) (r := up) (t := down)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _ _
  refine ⟨tensor_state a b,prepared a b,source_balanced _ _ _,?_,?_⟩
  · change source2 (lead z) (lead w) low high * source2 (mag z) (mag w) high low = z
    rw [entry_symm b.gram high low,(k _ _).1,(k _ _).1,mag_real,lead_mag]
  · change source2 (lead z) (lead w) up down * source2 (mag z) (mag w) down up = w
    rw [entry_symm b.gram down up,(k _ _).2,(k _ _).2,mag_real,lead_mag]

theorem disk_product {z w : ℂ} (p : disk z w) : productRegion z w := by
  obtain ⟨rfl,h⟩ := p
  rw [productRegion,norm_zero,Real.sqrt_zero,zero_add]
  nlinarith [Real.sq_sqrt (norm_nonneg w)]

theorem product_fixed {z w : ℂ} (p : disk z w) : Invariant whole (productBox z w) := by
  obtain ⟨rfl,-⟩ := p
  rw [productBox,show lead 0 = 0 by simp [lead],show mag 0 = 0 by simp [mag]]
  exact tensor_fixed (source_fixed _) (source_fixed _)

theorem predict {ρ : Table Box} (s : State ρ) {p : Profile}
    (a : signal ρ low = sumPart p) (b : signal ρ up = diffPart p) : rates ρ = p := by
  rw [four_rates s,a,b,encode]

end ClockNetwork.Intervene.PairTest
