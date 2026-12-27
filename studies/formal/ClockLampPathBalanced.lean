import Formal.ClockLampPathPhysical
import Formal.ClockLampPathPair

/-!
If the reader must serve both conventions on the same schedule,
allow a separate cut for each. The best guaranteed accuracy is
one half plus half the full-label advantage, as a supremum.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampPath
open Readout Resonance Register Offset Apparatus Grouped

open LampProfile LampCut LampOrbit LampLimit FiniteDial Spectrum Storage
variable {n : ℕ} {A : Type} [Fintype A] {a d z : ℝ}
open Stationary
variable {X : Type} [Fintype X] {F K P : Operator X} {b : ℝ}
variable (B : Bands K levels) (W : HiddenBit.Twins F K P b)
variable {u q : ℝ}
variable (f : SymmetricOp F) (s : SymmetricOp K) (c : Commute F K) (p : Sharp P)
include f s c p

theorem upper (H : 1/2+u ∈ upperBounds (unrestricted B W a))
    (R : Rule levels a A) {T : A × ZMod 2 → Operator (X × Fin 28)}
    (g : LampOrder.Reads R F B b (choice P) T) (θ τ : ℝ) :
    min (useCut B W R T true θ) (useCut B W R T false τ) ≤ 1/2+u/2 := by
  rw [read B W s p R g,read B W s p R g]
  have r := tradeoff B W f s c p H R θ τ
  exact min_le_iff.mpr (by by_contra! k; linarith)

theorem common (H : IsLUB (unrestricted B W a) (1/2+u)) (h : a ≠ 0) (z : ℝ) (m : 0 ≤ d)
    (t : 0 < u) (e : q < u) :
    IsLUB (both B W a z d q) (1/2+u/2) := by
  constructor
  · rintro x ⟨A,i,R,θ,τ,T,_,_,_,_,_,g,_,rfl⟩
    exact LampPath.upper B W f s c p H.1 R g θ τ
  intro x v
  by_contra! o
  obtain ⟨r,j,k⟩ := exists_between
    (max_lt (by linarith : 0 < u/2) (max_lt (by linarith : x-1/2 < u/2)
       (by linarith : q/2 < u/2)))
  have w := (le_max_left _ _).trans j.le
  obtain ⟨A,i,R,θ,τ,b',l,t',e₁,e₂,a₁,a₂,p'⟩ :=
    LampPath.split B W f s c p H h z m e w w (by linarith)
  have o' : max (x-1/2) (q/2) < r := (le_max_right _ _).trans_lt j
  have r₁ := (le_max_left _ _).trans_lt o'
  have r₂ := (le_max_right _ _).trans_lt o'
  obtain ⟨J,i',D,b'',k',l₁,l₂,h₁,h₂⟩ := improve B W R e₁ e₂
  rw [a₁] at h₁
  rw [a₁,a₂] at h₂
  have d'' : 1/2+q < LampCut.optimum B W D := by
    have u' := control B W D s p (by linarith only [m,t'] : θ ≤ τ)
    linarith only [h₁,h₂,u',r₂]
  obtain ⟨T,r',d',g⟩ := D.sample_joint b B f s c (binary p)
  have y : LampOrder.Reads D F B b (choice P) T := ⟨r',d',g⟩
  have y' : min (useCut B W D T true θ) (useCut B W D T false τ) ≤ x :=
    v ⟨J,i',D,θ,τ,T,b'',k',t',l₁,l₂,y,d'',rfl⟩
  rw [read B W s p D y,read B W s p D y] at y'
  rcases min_le_iff.mp y' with a'|a' <;> linarith only [r₁,h₁,h₂,a']

end ClockNetwork.LampPath
