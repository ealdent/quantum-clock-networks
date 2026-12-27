import Formal.ClockLampReturnWindow
import Formal.ClockLampReturnRecur

/-!
One family of binary conserved tests on the same stationary
pair. Each real setting reads the lamp response without a
postselection. These settings can use separate copies.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampReturn
open Readout Resonance Register Offset Apparatus Grouped

open LampLimit Spectrum Storage Selection Reservoir Stationary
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
      ∀ a : ℝ, a ≠ 0 →
        Eigen (taggedLaw φ ψ Q a) b (V W.u) ∧ Eigen (taggedLaw φ ψ Q a) b (V W.v) ∧
        Calibrated α β a ∧
        ∃ T : ℝ → Operator (S × Fin 28), ∀ t,
          Effect (T t) ∧ Commute (taggedLaw φ ψ Q a) (T t) ∧
          mean (T t) (V W.u) = response 1 1 a t ∧ mean (T t) (V W.v) = response α β a t ∧
          (|mean (T t) (V W.u) - mean (T t) (V W.v)| = 1 ↔ t = 0) ∧
          ∀ u, mean (T t) (V u) = mean P (flow B a b t u) := by
  obtain ⟨D⟩ := HiddenBit.physical_block φ ψ Q h k hd
  obtain ⟨α,β,o⟩ := LampLimit.setting
  have g := Offset.conserves Q s d
  have f : SymmetricOp F := lift_sym _ g.herm
  have r : SymmetricOp K := Offset.symmetric _ _ _ _
  have p : Storage.Sharp P := Storage.sharp
  let W := twins D f r o
  refine ⟨W,α,β,W.equal.local_eq B r,fun a j =>
    ⟨tag_energy φ ψ Q a s h k W.first,tag_energy φ ψ Q a s h k W.second,?_⟩⟩
  have z := LampLimit.target D B r o p f a b
  have C : Calibrated α β a := ⟨o,j,z.1,z.2⟩
  have c := (Offset.commutes _ _ _ g φ ψ).symm
  have l : Commute F P :=
    (Flag.free _ (Register.independentOp (copies G (Slots d)))).symm
  choose T m n e using fun t => Stationary.setting B a b t f c r (Storage.yes_effect p) l
  refine ⟨C,T,fun t => ⟨m t,n t,?_⟩⟩
  have i : mean (T t) (V W.u) = response 1 1 a t := by
    refine (e t W.u).trans ?_
    change mean P (flow B a b t (Density.startWord D)) = _
    rw [← Density.aligned]
    exact LampLimit.probability D B r p 1 1 _ _ _
  have q : mean (T t) (V W.v) = response α β a t := by
    refine (e t W.v).trans ?_
    exact LampLimit.probability D B r p α β _ _ _
  exact ⟨i,q,by rw [i,q]; exact C.perfect,e t⟩

end ClockNetwork.LampReturn
