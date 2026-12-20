import Formal.ClockDensityLamp

/-!
The lamp curve is a continuous scalar function on the whole real
line. Any two sampled values trap the intermediate probabilities
in the same time interval, in either temporal order.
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

theorem continuous_flow (a b : ℝ) (u : X → ℂ) : Continuous (fun t => flow B a b t u) := by
  simp only [Stationary.flow,LinearMap.sum_apply,LinearMap.smul_apply]
  apply continuous_finset_sum
  intro i _
  unfold rotation
  fun_prop

theorem continuous_mean (P : Operator X) : Continuous (fun u => mean P u) := by
  have h := P.continuous_of_finiteDimensional
  unfold mean dot
  apply Complex.continuous_re.comp
  apply continuous_finset_sum
  intro i _
  fun_prop

theorem continuous_light (a b : ℝ) : Continuous (light D B a b) :=
  (continuous_mean P).comp (continuous_flow B a b (startWord D))

theorem between {f : ℝ → ℝ} (h : Continuous f) {x y L H r : ℝ}
    (u : x ∈ Set.Icc L H) (v : y ∈ Set.Icc L H) (l : f x ≤ r) (j : r ≤ f y) :
    ∃ t ∈ Set.Icc L H, f t = r := by
  rcases le_total x y with g|g
  · obtain ⟨t,⟨w,d⟩,e⟩ := intermediate_value_Icc g h.continuousOn ⟨l,j⟩
    exact ⟨t,⟨u.1.trans w,d.trans v.2⟩,e⟩
  obtain ⟨t,⟨w,d⟩,e⟩ := intermediate_value_Icc' g h.continuousOn ⟨l,j⟩
  exact ⟨t,⟨v.1.trans w,d.trans u.2⟩,e⟩

end ClockNetwork.Density
