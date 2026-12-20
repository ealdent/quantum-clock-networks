import Formal.ClockPhaseDriftCost

/-!
A nonempty relatively open calibration patch contains a
short segment of a resolving drift. This covers arbitrary
small coordinate tolerances, centered at any calibration.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PhaseDrift
open Readout Resonance Register Offset Apparatus Grouped

open OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open scoped ComplexConjugate ComplexOrder
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {F H : Z → ℝ} {ρ σ : Mat Z} {T : Operator Z} {M : Operator (I → Z)}
variable {p q : I → Z → ℂ} {d : Z → ℂ} {S R : Finset Z} {v w : Z → ℂ}
variable {i j : Z} {s t : ℝ} {f : Bool}
open ToneRead (spin signed)
variable {G : Z → ℝ} {a : I → ℝ} {δ : ℝ} {n : ℕ}


omit [Fintype Z] in
theorem continuous (G : Z → ℝ) (d : Z → ℂ) :
    Continuous (fun t => Batch.start G t d) := by
  apply continuous_pi
  intro i
  simp only [Batch.start,Pi.mul_apply,ExchangeRead.phase,spin,rotation]
  fun_prop

omit [Fintype Z] in
theorem includes {U : Set (Z → ℂ)} (u : IsOpen U) (m : d ∈ U) (G : Z → ℝ) :
    ∃ δ > (0:ℝ), ∀ e, Segment G d δ e → e ∈ U := by
  have a := u.preimage (continuous G d)
  have y : Batch.start G 0 d = d := by
    funext i
    simp [Batch.start,ExchangeRead.phase,spin,rotation]
  obtain ⟨δ,b,h⟩ := Metric.isOpen_iff.mp a 0 (show Batch.start G 0 d ∈ U by rwa [y])
  refine ⟨δ,b,?_⟩
  rintro _ ⟨t,⟨p,q⟩,rfl⟩
  exact h (show t ∈ Metric.ball (0:ℝ) δ by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg p];exact q)

theorem patch (h : State ρ) (g : ExchangeRead.Stationary H ρ)
    {U : Set (Z → ℂ)} (u : IsOpen U) (m : d ∈ U) (p : UnitPhases d) :
    Possible (fun e => UnitPhases e ∧ e ∈ U) F ρ n ↔ Achievable H F ρ n := by
  obtain ⟨G,b,_⟩ := detune F one_pos
  obtain ⟨δ,q,l⟩ := includes u m G
  exact classification h g p (full b ρ) q (fun _ y => y.1)
    (fun e y => ⟨unit_segment p y,l e y⟩)

theorem tiny (h : State ρ) (g : ExchangeRead.Stationary H ρ)
    (p : UnitPhases d) (b : 0 < δ) :
    Possible (fun e => UnitPhases e ∧ dist e d < δ) F ρ n ↔ Enough F ρ n :=
  (patch h g Metric.isOpen_ball (Metric.mem_ball_self b) p).trans
    (OrbitRead.classification h g)

end ClockNetwork.PhaseDrift
