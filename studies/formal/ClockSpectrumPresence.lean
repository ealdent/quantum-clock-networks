import Formal.ClockSpectrumOccupied

/-!
At two or more ticks every root of every legal block occurs for
every normalized source pair. A spectator dimension is unnecessary.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Spectrum
open Readout Resonance Register Offset Apparatus

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Selection

def Level (H : Operator X) (t : ℝ) := ∃ u, u ≠ 0 ∧ Eigen H t u

variable (A B : Family (ZMod d) X) (φ ψ : Source d)
variable (h : weight φ=1) (k : weight ψ=1)
include h k

theorem presence (hd : 2 ≤ d) (a b r : Bool) (t : ℝ)
    (c : characteristic (bit a) (bit b) (bit r) t=0) :
    Level (Offset.law A B φ ψ) t := by
  letI : Fact (1 < d) := ⟨hd⟩
  have j : weight (initialState A B) = 1 := signal_unit ..
  obtain ⟨⟨⟨x,_⟩,_⟩,_⟩ := active (initialState A B) (by rw [Ne,← weight_zero,j]; norm_num)
  letI : Nonempty X := ⟨x⟩
  obtain ⟨α,u,m⟩ := directions φ h a
  obtain ⟨β,v,n⟩ := directions ψ k b
  obtain ⟨w,p,q⟩ := directions (initialState A B) j r
  obtain ⟨f,e,g⟩ := possible _ _ _ _ c
  exact ⟨_,occupied A B u v p e,lift f A B φ ψ h k m n q t g⟩

theorem restriction (t : ℝ) (m : Level (Offset.law A B φ ψ) t) :
    (∃ a b r : Bool, characteristic (bit a) (bit b) (bit r) t = 0) ∨
    t=1 ∨ t=2 ∨ t=3 := by
  obtain ⟨v,n,q⟩ := m
  obtain ⟨a,b,r,f,g,s⟩ := complete A B φ ψ h k v n t q
  rcases necessary _ _ _ _ _ g s with j|j
  · exact Or.inl ⟨a,b,r,j⟩
  right
  cases a <;> cases b <;> norm_num [bit] at j <;> tauto

end ClockNetwork.Spectrum
