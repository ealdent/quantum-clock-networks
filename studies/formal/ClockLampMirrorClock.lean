import Formal.ClockLampMirrorResult

/-!
Both reflected preparations are physical, with a common
bright input, the same local states, and the very same
family of energy-conserving detector settings.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampMirror
open Readout Resonance Register Offset Apparatus Grouped

open LampReturn LampDirection LampLimit Spectrum Storage Selection Reservoir Stationary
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

theorem stationary (hd : 2 ≤ d) {a H : ℝ} (j : a*H = 864/125) :
    ∃ (T : ℝ → Operator (S × Fin 28)) (x : S → ℂ) (α β : ℂ),
      Calibrated α β a ∧ α ≠ conj α ∧
      (∀ t, Effect (T t) ∧ Commute (taggedLaw φ ψ Q a) (T t)) ∧
      (∀ μ ν, Setting μ ν → Calibrated μ ν a ∧ ∃ W : HiddenBit.Twins F K P b,
        W.u = x ∧ HiddenBit.LocalEquals (V x) (V W.v) ∧
        Eigen (taggedLaw φ ψ Q a) b (V x) ∧ Eigen (taggedLaw φ ψ Q a) b (V W.v) ∧
        ∀ t, mean (T t) (V x) = response 1 1 a t ∧ mean (T t) (V W.v) = response μ ν a t) ∧
      ∀ {Y : Type} (task : Task Y),
        (Whole a task ↔ Factors α a task) ∧ (Fourteen a H task ↔ Factors α a task) := by
  have r : a ≠ 0 := by intro e; rw [e,zero_mul] at j; norm_num at j
  obtain ⟨_,α,β,_,l⟩ := LampReturn.stationary φ ψ Q s h k hd
  obtain ⟨_,_,C,T,m⟩ := l a r
  obtain ⟨D⟩ := HiddenBit.physical_block φ ψ Q h k hd
  refine ⟨T,Density.startWord D,α,β,C,distinct_phase C.toSetting,
    fun t => ⟨(m t).1,(m t).2.1⟩,?_,fun {_} task => ?_⟩
  · intro μ ν o
    have f : SymmetricOp F := lift_sym _ (Offset.conserves Q s d).herm
    have w : SymmetricOp K := Offset.symmetric _ _ _ _
    have p : Storage.Sharp P := Storage.sharp
    have z := LampLimit.target D B w o p f a b
    let W := twins D f w o
    refine ⟨⟨o,r,z.1,z.2⟩,W,rfl,W.equal.local_eq B w,tag_energy φ ψ Q a s h k W.first,
      tag_energy φ ψ Q a s h k W.second,fun t => ?_⟩
    have e := (m t).2.2.2.2.2
    refine ⟨(e _).trans ?_,(e W.v).trans (LampLimit.probability D B w p μ ν _ _ _)⟩
    rw [← Density.aligned]
    exact LampLimit.probability D B w p 1 1 _ _ _
  have y := complete C (resolved j) task
  exact ⟨y.1,y.2.1⟩

end ClockNetwork.LampMirror
