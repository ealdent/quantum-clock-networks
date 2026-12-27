import Formal.ClockDensityNormalize

/-!
The one-parameter relative evolution can approach every target
in the two-phase construction. The same bound on waiting in the
clock parameter works for both bright and dark targets.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Density
open Readout Resonance Register Offset Apparatus Grouped

open Storage Spectrum HiddenBit Stationary Selection
variable {X : Type} [Fintype X]
variable {F K P : Operator X} {e a b t : ℝ}
variable (D : HiddenBit.Block F K P e) (B : Bands K levels) (s : SymmetricOp K)

include s
theorem approach (a b : ℝ) (h : a ≠ 0) {ε : ℝ} (p : 0 < ε) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ α β : ℂ, Complex.normSq α = 1 → Complex.normSq β = 1 →
      ∀ T : ℝ, ∃ t ∈ Set.Icc T (T+L),
      weight (flow B a b t (startWord D) - base a b t • desired D α β) ≤ ε^2 := by
  obtain ⟨L,d,u⟩ := uniform (four_independent h) p
  refine ⟨L,d,?_⟩
  intro α β j k T
  obtain ⟨t,w,r⟩ := u (fun i => mask α β (index i)) (fun _ => mask_unit j k _) T
  refine ⟨t,w,ray B s (start_weight D) (points D B s α β) ?_⟩
  intro i g
  rcases present D B s i g with rfl | ⟨l,rfl⟩
  · rw [show mask α β 24 = 1 by simp [mask],mul_one,base,sub_self,norm_zero]
    exact p.le
  rw [relative]
  exact (r l).le

end ClockNetwork.Density
