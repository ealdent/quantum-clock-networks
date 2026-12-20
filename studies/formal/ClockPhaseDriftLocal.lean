import Formal.ClockPhaseDriftModulate

/-!
For a fixed batch size the same finite set of drift
values tests all schedules and all effects. In particular
zero probability on a tiny half-open interval suffices.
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


theorem grid (h : State ρ) (p : UnitPhases d) (c : Resolves G ρ) (b : 0 < δ)
    (I : Type) [Fintype I] :
    ∃ s > (0:ℝ), (∀ k : Fin (width G I), sample s k ∈ Set.Ico 0 δ) ∧
      ∀ (M : Operator (I → Z)), Effect M → ∀ F a f,
        (∀ k : Fin (width G I), Batch.chance M F ρ a
          (Batch.start G (sample s k) d) f = 0) ↔
        ∀ e, UnitPhases e → Batch.chance M F ρ a e f = 0 := by
  obtain ⟨s,q,u⟩ := small (frequency (I:=I) G) (width G I) b
  exact ⟨s,q.1,u,fun _ y _ _ _ =>
    ⟨force h y p c q,fun z _ => z _ (unit_start G _ p)⟩⟩

def Segment (G : Z → ℝ) (d : Z → ℂ) (δ : ℝ) (e : Z → ℂ) :=
  ∃ t ∈ Set.Ico 0 δ, e = Batch.start G t d

omit [Fintype Z] in
theorem unit_segment {e : Z → ℂ} (p : UnitPhases d) (b : Segment G d δ e) :
    UnitPhases e := by
  obtain ⟨t,_,rfl⟩ := b
  exact unit_start G t p

theorem extend (h : State ρ) (y : Effect M) (p : UnitPhases d)
    (c : Resolves G ρ) (b : 0 < δ) :
    (∀ e, Segment G d δ e → Batch.chance M F ρ a e f = 0) ↔
    ∀ e, UnitPhases e → Batch.chance M F ρ a e f = 0 := by
  obtain ⟨s,_,u,r⟩ := grid h p c b I
  exact ⟨fun z => (r M y F a f).mp (fun k => z _ ⟨_,u k,rfl⟩),
    fun z e g => z e (unit_segment p g)⟩

theorem lower (h : State ρ) (y : Effect M) (p : UnitPhases d)
    (c : Resolves G ρ) (b : 0 < δ)
    (z : ∀ t ∈ Set.Ico 0 δ, Batch.chance M F ρ a (Batch.start G t d) (!f) = 0)
    {e : Z → ℂ} (q : UnitPhases e) (v : 0 < Batch.chance M F ρ a e f) :
    Enough F ρ (Fintype.card I) := by
  apply Batch.lower h y _ q v
  apply (extend h y p c b).mp
  rintro _ ⟨t,m,rfl⟩
  exact z t m

end ClockNetwork.PhaseDrift
