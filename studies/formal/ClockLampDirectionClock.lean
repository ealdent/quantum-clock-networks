import Formal.ClockLampDirectionDecision

/-!
An invariant test for each setting, on a common pair of
stationary inputs. The estimator sees the index and contrast
data only. The tested family uses the same scale for both
directions, with an unknown offset.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampDirection
open Readout Resonance Register Offset Apparatus Grouped

open LampReturn LampLimit Spectrum Storage Selection Reservoir Stationary
open scoped ComplexConjugate
variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]
variable (φ ψ : Source d) {G : Operator X} {δ : ℝ} (Q : Pair G δ)
variable (s : SymmetricOp G) (h : weight φ = 1) (k : weight ψ = 1)

local notation "S" => Space d (Bank d X)
local notation "F" => free G d
local notation "K" => prepTerm φ ψ Q
local notation "P" => lamp d (Bank d X)
local notation "B" => Stationary.bands φ ψ Q h k
local notation "b" => Register.total d δ
local notation "V" => Stationary.attach φ ψ Q h k
include s h k

theorem stationary (hd : 2 ≤ d) :
    ∃ (W : HiddenBit.Twins F K P b) (α β : ℂ), HiddenBit.LocalEquals (V W.u) (V W.v) ∧
      ∀ a H : ℝ, a*H = 864/125 →
        Eigen (taggedLaw φ ψ Q a) b (V W.u) ∧ Eigen (taggedLaw φ ψ Q a) b (V W.v) ∧
        Calibrated α β a ∧
        (∀ t u f g, (∀ i < 14, record α β a H t f i = record α β a H u g i) →
          f = g ∧ t = u) ∧
        (∃ (D : (Fin 14 → ℝ) → Bool) (ε : ℝ), 0 < ε ∧
          ∀ t f x, Close x α β a H t f ε → D x = f) ∧
        ∀ t f, ∃ T : Fin 14 → Operator (S × Fin 28), ∀ i,
          Effect (T i) ∧ Commute (taggedLaw φ ψ Q a) (T i) ∧
          mean (T i) (V W.u) - mean (T i) (V W.v) = record α β a H t f i.val := by
  obtain ⟨W,α,β,y,r⟩ := LampReturn.stationary φ ψ Q s h k hd
  refine ⟨W,α,β,y,fun a H p => ?_⟩
  have b' : a ≠ 0 := by intro e;rw [e,zero_mul] at p;norm_num at p
  obtain ⟨u,v,C,T,l⟩ := r a b'
  refine ⟨u,v,C,fun _ _ _ _ => identify C (resolved p),
    decide_direction C.toSetting (resolved p),fun t f => ?_⟩
  let z := fun i : Fin 14 => t + if f then i.val*H else -(i.val*H)
  refine ⟨T ∘ z,fun i => ?_⟩
  obtain ⟨x,q,d,w,_⟩ := l (z i)
  exact ⟨x,q,(congrArg₂ (· - ·) d w)⟩

end ClockNetwork.LampDirection
