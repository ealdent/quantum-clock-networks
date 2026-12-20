import Formal.ClockSpectralDirectionBuckets

/-!
Finite-frequency Kronecker approximation with arbitrary
integer relations. Compatible target phases are reached
to any positive accuracy in every long enough interval.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SpectralDirection
open Readout Resonance Register Offset Apparatus Grouped

open Density Storage
open scoped ComplexConjugate
variable {I J : Type} [Fintype I] {ω : I → ℝ} {z c : I → ℂ} {ε : ℝ}

theorem approximate (h : Compatible ω z) (q : ∀ i, ‖z i‖ = 1) (p : 0 < ε) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ T : ℝ, ∃ t ∈ Set.Icc T (T+L),
      ∀ i, ‖rotation (ω i) t - z i‖ < ε := by
  let δ := min ε 1
  have b : 0 < δ := lt_min p zero_lt_one
  obtain ⟨n,d⟩ := Density.order (Fintype.card I) b (min_le_right ε 1)
  obtain ⟨x,l⟩ := substantial h q (pow_nonneg (by nlinarith [show δ ≤ 1 from min_le_right _ _]) n) d
  let μ := move ω (2*n)
  let c := coefficient (2*n) z
  refine ⟨lengthFor (fun y : Set.range μ => y.val) x,?_,?_⟩
  · exact sum_nonneg fun _ _ => FiniteDial.delay_nn _
  intro T
  obtain ⟨t,w,m⟩ := peak Subtype.val_injective (PhaseCode.grouped μ c) x T
  rw [PhaseCode.original] at m
  dsimp only [μ,c] at m
  rw [← Density.expansion] at m
  exact ⟨t,w,fun i => (Density.close q b (l.trans_le m) i).trans_le (min_le_left _ _)⟩

end ClockNetwork.SpectralDirection
