import Formal.ClockLampFilterResult

/-!
Put the statistical guarantee directly on the means of
conserved binary effects for the stationary hidden pair.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampFilter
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

open LampTrials LampMirror

theorem stationary (hd : 2 ≤ d) {a H : ℝ} (j : a*H = 864/125) :
    (experiment H decode 3920).calls = 109760 ∧
    ∃ (T : ℝ → Operator (S × Fin 28)) (x : S → ℂ),
      (∀ t, Effect (T t) ∧ Commute (taggedLaw φ ψ Q a) (T t)) ∧
      ∀ μ ν, Setting μ ν → ∃ W : HiddenBit.Twins F K P b,
        W.u = x ∧ HiddenBit.LocalEquals (V x) (V W.v) ∧
        Eigen (taggedLaw φ ψ Q a) b (V x) ∧ Eigen (taggedLaw φ ψ Q a) b (V W.v) ∧
        ∀ t f c, 99/100 ≤
          (experiment H decode 3920).hit
            (fun i z => mean (T (delay t f z)) (V (if i = c then x else W.v)))
            (answer μ ν t f c) := by
  obtain ⟨T,x,_,_,_,_,r,m,_⟩ := LampMirror.stationary φ ψ Q s h k hd j
  refine ⟨(certified j).1,T,x,r,?_⟩
  intro μ ν l
  obtain ⟨C,W,u,o,y,z,g⟩ := m μ ν l
  refine ⟨W,u,o,y,z,fun t f c => ?_⟩
  have p : (fun (i : Bool) (v : ℝ) => mean (T (delay t f v)) (V (if i = c then x else W.v))) =
      column μ ν a t f c := by
    funext i v
    unfold column
    split <;> [exact (g _).1; exact (g _).2]
  rw [p]
  exact (certified j).2 _ _ C t f c

end ClockNetwork.LampFilter
