import Formal.ClockDensityApproach

/-!
Any sharp lamp has probability bounded by squared distance to
its kernel. Its missed probability has the analogous bound for
the lit subspace. This gives near-perfect contrast along one orbit.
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

theorem dim {u v : X → ℂ} (p : Storage.Sharp P) (h : P v = 0) :
    mean P u ≤ weight (u-v) := by
  have d := p.split (u-v)
  rw [map_sub,h,sub_zero] at d
  rw [p.probability,← d]
  exact le_add_of_nonneg_right (weight_nn _)

theorem lit {u v : X → ℂ} (p : Storage.Sharp P) (h : P v = v) :
    weight u - mean P u ≤ weight (u-v) := by
  have d := p.split (u-v)
  rw [map_sub,h,show u-v-(P u-v) = u-P u by abel] at d
  rw [p.probability,← d,← p.split u,add_sub_cancel_left]
  exact le_add_of_nonneg_left (weight_nn _)

def light (a b t : ℝ) := mean P (flow B a b t (startWord D))

include s
theorem contrast (p : Storage.Sharp P) (a b : ℝ) (h : a ≠ 0) {ε : ℝ} (v : 0 < ε) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ T : ℝ,
      (∃ t ∈ Set.Icc T (T+L), light D B a b t ≤ ε^2) ∧
      (∃ t ∈ Set.Icc T (T+L), 1-ε^2 ≤ light D B a b t) := by
  obtain ⟨L,d,q⟩ := approach D B s a b h v
  obtain ⟨α,β,j,k,g⟩ := dark D
  refine ⟨L,d,fun T => ?_⟩
  obtain ⟨t,u,r⟩ := q α β j k T
  obtain ⟨x,y,z⟩ := q 1 1 (by simp) (by simp) T
  refine ⟨⟨t,u,le_trans (dim p ?_) r⟩,x,y,?_⟩
  · rw [map_smul,g,smul_zero]
  have m := le_trans (lit p (v:=base a b x • desired D 1 1)
    (by rw [aligned,map_smul,on D])) z
  rw [constant_weight B a b s,start_weight] at m
  unfold light
  linarith

end ClockNetwork.Density
