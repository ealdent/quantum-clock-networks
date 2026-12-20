import Formal.ClockDensityContinuous

/-!
Every closed subinterval inside (0,1) occurs in every sufficiently
long clock interval. In particular individual interior probabilities
are attained exactly, however late the starting parameter.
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

def Repeats (f : ℝ → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ L : ℝ, 0 ≤ L ∧ ∀ T : ℝ, ∀ r ∈ Set.Icc η (1-η),
    ∃ t ∈ Set.Icc T (T+L), f t = r

include s in
theorem recurrent (p : Storage.Sharp P) (a b : ℝ) (h : a ≠ 0) :
    Repeats (light D B a b) := by
  intro η j
  obtain ⟨L,d,q⟩ := contrast D B s p a b h (Real.sqrt_pos_of_pos j)
  refine ⟨L,d,fun T r g => ?_⟩
  obtain ⟨⟨t,w,y⟩,⟨u,v,z⟩⟩ := q T
  rw [Real.sq_sqrt j.le] at y z
  exact between (continuous_light D B a b) w v (y.trans g.1) (g.2.trans z)

theorem Repeats.hit {f : ℝ → ℝ} (h : Repeats f) {r : ℝ} (g : r ∈ Set.Ioo (0:ℝ) 1)
    (T : ℝ) : ∃ t > T, f t = r := by
  obtain ⟨L,_,q⟩ := h (min r (1-r)) (lt_min g.1 (sub_pos.mpr g.2))
  obtain ⟨t,b,e⟩ := q (T+1) r ⟨min_le_left _ _,by linarith [min_le_right r (1-r)]⟩
  exact ⟨t,by linarith [b.1],e⟩

end ClockNetwork.Density
