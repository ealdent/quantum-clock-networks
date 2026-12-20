import Formal.ClockLampReturnPeriod

/-!
There are common near periods for every conditional experiment.
The same translation works for every initial time and all 28
bands. It works on either side of any prescribed deadline.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampReturn
open Readout Resonance Register Offset Apparatus Grouped

open Spectrum FiniteDial Stationary Storage Density LampLimit
open scoped ComplexConjugate
variable {a t s : ℝ}

def Near (a ε τ : ℝ) := ∀ t i,
  ‖LampLimit.dial levels a (t+τ) i - LampLimit.dial levels a t i‖ < ε

theorem common (a : ℝ) {ε : ℝ} (e : 0 < ε) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ T : ℝ, ∃ τ ∈ Set.Icc T (T+L), Near a ε τ := by
  let ω := fun i => -(a*levels i)
  have v : PhaseCode.Compatible ω ω := fun _ h => h
  obtain ⟨L,j,m⟩ := PhaseCode.approach v 0 e
  refine ⟨L,j,fun T => ?_⟩
  obtain ⟨τ,k,g⟩ := m T
  refine ⟨τ,k,fun t i => ?_⟩
  have d : rotation (ω i) 0 = 1 := by simp [rotation]
  change ‖rotation (ω i) (t+τ) - rotation (ω i) t‖ < ε
  rw [Onset.shift,← mul_sub_one,norm_mul,mod_one,one_mul,← d]
  exact g i

theorem remote (a : ℝ) {ε : ℝ} (e : 0 < ε) (M : ℝ) :
    (∃ τ < -M, Near a ε τ) ∧ ∃ τ > M, Near a ε τ := by
  obtain ⟨L,_,g⟩ := common a e
  obtain ⟨t,h,i⟩ := g (-M-1-L)
  obtain ⟨r,j,k⟩ := g (M+1)
  exact ⟨⟨t,by linarith [h.2],i⟩,r,by linarith [j.1],k⟩

open Selection Reservoir
theorem Near.all {ε τ : ℝ} (r : Near a ε τ) (e : 0 < ε)
    {X : Type} [Fintype X] {K M : Operator X} (B : Bands K levels)
    (w : SymmetricOp K) (b : ℝ) (u : X → ℂ) (h : weight u = 1)
    (f : Effect M) (t : ℝ) :
    |mean M (flow B a b (t+τ) u) - mean M (flow B a b t u)| ≤ ε :=
  LampOrder.conditional B w f b h e (r t)

end ClockNetwork.LampReturn
