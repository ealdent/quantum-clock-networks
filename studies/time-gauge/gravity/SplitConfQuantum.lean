import SplitConfQuantumLower

/-! # A necessary condition for any strong limit of conformal vacuum columns -/
noncomputable section
namespace ADM.Split.FlatPair.Conformal
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat
open scoped BigOperators Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 950000
set_option maxRecDepth 3000
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A

variable {n : ℕ}

variable {w f : R} {τ : Type*} {l : Filter τ} {N : τ → ℕ} {y : Finite.Space}

/-- Neither the momentum nor the candidate limit needs to vanish.
The backgrounds may even have antisymmetric raw metric components. -/
theorem exit_raw (hw : ∀ x, 0 < eval x w) (hf : f ≠ 0) (hN : Tendsto N l atTop)
    (z : ∀ i, Raw (N i)) (d : τ → ℝ) (b : τ → Finite.Space)
    (hz : ∀ᶠ i in l, AtMetric w (z i)) (hb : ∀ᶠ i in l, Silent (N i) (b i))
    (h : Tendsto (fun i => Finite.embed (displaced f (z i) (d i) 1) - b i) l (𝓝 y)) :
    Tendsto (fun i => cost (N i) (d i)) l (𝓝 0) := by
  have hp := half_pos (amplitude_pos hw hf)
  have ht := (unit_moving (detector_pos hw hf) hN h).norm.div_const (amplitude w f / 2)
  rw [norm_zero, zero_div] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => cost_nonneg _ _) ?_ ht
  filter_upwards [hN.eventually (response_floor hw hf), hz, hb] with i hi he hs
  rw [le_div_iff₀ hp, mul_comm]
  exact hi (z i) (d i) (b i) he hs

theorem exit_for (hw : ∀ x, 0 < eval x w) (hf : f ≠ 0) (hN : Tendsto N l atTop)
    (p : ∀ i, Cell (N i) → Tensor ℝ) (d : τ → ℝ) (b : τ → Repeat.State)
    (hb : ∀ᶠ i in l, ∀ x : Cell (N i), Grid.gram (packet x) (b i) = 0)
    (h : Tendsto (fun i => Finite.embed (column w f (p i) (d i) - b i)) l (𝓝 y)) :
    Tendsto (fun i => cost (N i) (d i)) l (𝓝 0) := by
  refine exit_raw hw hf hN (fun i => conformal (sample (N i) w) (p i)) d
    (fun i => Finite.embed (b i)) (Eventually.of_forall fun _ => atMetric_conformal _ _)
    (hb.mono fun _ he => silent_of_gram he) (y := y) ?_
  simpa only [column, map_sub] using h

/-- The scalar subtraction, the real width and all raw momentum entries
may vary arbitrarily along the refinement. -/
theorem exit_scalar (hw : ∀ x, 0 < eval x w) (hf : f ≠ 0) (hN : Tendsto N l atTop)
    (p : ∀ i, Cell (N i) → Tensor ℝ) (d : τ → ℝ) (c : τ → ℂ)
    (h : Tendsto (fun i => Finite.embed
      (column w f (p i) (d i) - c i • (1 : Repeat.State))) l (𝓝 y)) :
    Tendsto (fun i => cost (N i) (d i)) l (𝓝 0) := by
  refine exit_for hw hf hN p d (fun i => c i • (1 : Repeat.State)) ?_ h
  filter_upwards [hN.eventually (eventually_ge_atTop 20)] with i hi x
  rw [Grid.gram_smul_right, packet_vacuum hi, mul_zero]

theorem exit_column (hw : ∀ x, 0 < eval x w) (hf : f ≠ 0) (hN : Tendsto N l atTop)
    (p : ∀ i, Cell (N i) → Tensor ℝ) (d : τ → ℝ)
    (h : Tendsto (fun i => Finite.embed (column w f (p i) (d i))) l (𝓝 y)) :
    Tendsto (fun i => cost (N i) (d i)) l (𝓝 0) := by
  apply exit_scalar hw hf hN p d (fun _ => 0) (y := y)
  simpa only [zero_smul, sub_zero] using h

#print axioms exit_raw
#print axioms exit_for
#print axioms exit_scalar
#print axioms exit_column

end ADM.Split.FlatPair.Conformal
