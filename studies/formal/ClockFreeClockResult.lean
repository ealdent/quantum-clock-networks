import Formal.ClockFreeClockTest

/-!
A single set of reflection controls tests full dimension on all networks. When this succeeds the normalized zero projection contains every relative route and no distinguished input position.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FreeClock
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection
open UnitaryAverage (BasisChange)
open WalkProbe (Bit Qubit act Probe home Reduced)
open scoped Matrix ComplexConjugate
variable {V E D X : Type} {r x y : V} {a b : E} {u v : List E}
variable {F : E → D → D} {z : D} {M : E → Mat Bit} {n : ℕ}
variable {G : V → E → V → Prop}
open WalkClock

open scoped ComplexOrder MatrixOrder
variable [Fintype V] [Fintype E] {T : V → Mat Bit}

structure Source (G : V → E → V → Prop) (M : E → Mat Bit) (ρ : Mat (V × Bit)) : Prop where
  state : State ρ
  spectral : ∃ P, Spectral (H G M) P ∧ ρ = (Fintype.card Bit : ℂ)⁻¹ • P

theorem Source.unique {ρ σ : Mat (V × Bit)} (a : Source G M ρ) (b : Source G M σ) :
    ρ = σ := by
  obtain ⟨P,h,rfl⟩ := a.spectral
  obtain ⟨Q,j,rfl⟩ := b.spectral
  rw [h.unique j]

theorem source (t : Frame G M T) (c : Connected G r) : Source G M (law T) :=
  ⟨prepared t r,_,spectral t c,rfl⟩

theorem identified (p : Probe M n) (c : Connected G r) (d : size G M = 2) :
    ∃! ρ : Mat (V × Bit), Source G M ρ := by
  obtain ⟨T,t,_⟩ := frames c ((complete p c).mp d) (controls p)
  exact ⟨law T,source t c,fun _ a => a.unique (source t c)⟩

theorem physical (E : Type) [Fintype E] :
    ∃ (M : E → Mat Bit) (n : ℕ), Probe M n ∧
      ∀ (V : Type) (_ : Fintype V) (G : V → E → V → Prop) (r : V), Connected G r →
        (H G M).PosSemidef ∧ (size G M = 2 ↔ Consistent G r) ∧
        (size G M = 2 ↔ Free G r) ∧
        (size G M = 2 → ∃ ρ : Mat (V × Bit), Source G M ρ ∧
           H G M * ρ = 0 ∧ ρ * H G M = 0 ∧
           (∀ x, (block ρ x x).trace = (Fintype.card V : ℂ)⁻¹) ∧
           (∀ x y u, Walk G x y u → relative ρ y x = productOf M u) ∧
           (∀ x y a b u v, Walk G x y u → Walk G a b v →
             (record ρ y x = record ρ b a ↔ reduce u = reduce v))) := by
  obtain ⟨M,n,p⟩ := WalkProbe.available (E:=E) (k:=Fintype.card E) Nat.lt_two_pow_self.le
  refine ⟨M,_,p,fun V f G r c => ⟨positive _ _,complete p c,detects p c,fun d => ?_⟩⟩
  obtain ⟨T,t,_⟩ := frames c ((complete p c).mp d) (controls p)
  exact ⟨law T,source t c,(stationary t c).1,(stationary t c).2,trace t,
    fun _ _ _ a => transport t a,fun _ _ _ _ _ _ a b => labels p t t a b⟩

end ClockNetwork.FreeClock
