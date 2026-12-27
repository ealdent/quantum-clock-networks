import Formal.ClockDensityRate

/-!
A continuous form of Kronecker approximation, obtained by finite
character cancellation. One interval length works simultaneously
for every target and for every starting time.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Density
open Readout Resonance Register Offset Apparatus Grouped

open Storage
variable {Y : Type} [Fintype Y] {ω : Y → ℝ}
open scoped ComplexConjugate

theorem uniform (e : Independent ω) {ε : ℝ} (p : 0 < ε) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ z : Y → ℂ, (∀ i, ‖z i‖ = 1) → ∀ T : ℝ,
      ∃ t ∈ Set.Icc T (T+L), ∀ i, ‖rotation (ω i) t-z i‖ < ε := by
  let δ := min ε 1
  have b : 0 < δ := lt_min p zero_lt_one
  obtain ⟨n,d⟩ := order (Fintype.card Y) b (min_le_right ε 1)
  obtain ⟨j,u⟩ := large (Y:=Y) (z:=fun _ => 1) (fun _ => norm_one) (2*n) d
  refine ⟨lengthFor (Storage.move ω (2*n)) j,?_,?_⟩
  · exact sum_nonneg fun _ _ => FiniteDial.delay_nn _
  intro z s T
  obtain ⟨t,g,h⟩ := peak (no_ties e (2*n)) (coefficient (2*n) z) j T
  rw [← expansion,magnitude s] at h
  have k := close s b (u.trans_le h)
  exact ⟨t,g,fun i => (k i).trans_le (min_le_left _ _)⟩

end ClockNetwork.Density
