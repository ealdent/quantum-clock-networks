import Formal.ClockLampReturnRecur

/-!
Binary questions on fresh samples. One can change the
preparation, system effect and time offset at every node.
A shared near period controls all these probabilities.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampReturn
open Readout Resonance Register Offset Apparatus Grouped

open Spectrum FiniteDial Stationary Storage Density LampLimit
open scoped ComplexConjugate
variable {a t s : ℝ}
open Selection Reservoir
variable {ε τ : ℝ} {I : Type} [Fintype I]

structure Question (a : ℝ) where
  yes : ℝ → ℝ
  valid : ∀ t, yes t ∈ Set.Icc (0:ℝ) 1
  stable : ∀ {ε τ : ℝ}, 0 < ε → Near a ε τ → ∀ t, |yes (t+τ)-yes t| ≤ ε

def measure {X : Type} [Fintype X] {K M : Operator X} (B : Bands K levels)
    (w : SymmetricOp K) (a b r : ℝ) (u : X → ℂ) (h : weight u = 1)
    (f : Effect M) : Question a where
  yes t := mean M (flow B a b (t+r) u)
  valid t := ⟨f.lower _,(f.upper _).trans_eq (by rw [constant_weight B _ _ w,h])⟩
  stable e q t := by
    rw [add_right_comm t]
    exact q.all e B w b u h f (t+r)

theorem Question.multiple (p : Question a) (e : 0 < ε) (q : Near a ε τ) (t : ℝ) (n : ℕ) :
    |p.yes (t+n*τ)-p.yes t| ≤ n*ε := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,add_mul,one_mul,one_mul,← add_assoc]
    exact (abs_sub_le _ (p.yes (t+n*τ)) _).trans
      ((add_le_add (p.stable e q _) ih).trans_eq (add_comm _ _))

inductive Plan (a : ℝ) (I : Type) [Fintype I] where
  | report (w : I → ℝ) (h : ∀ i, 0 ≤ w i) (g : ∑ i, w i ≤ 1)
  | ask (p : Question a) (y n : Plan a I)

namespace Plan

def depth : Plan a I → ℕ
  | .report .. => 0
  | .ask _ y n => max y.depth n.depth + 1

def chance (t : ℝ) (i : I) : Plan a I → ℝ
  | .report w _ _ => w i
  | .ask p y n => p.yes t * y.chance t i + (1-p.yes t) * n.chance t i

end Plan

end ClockNetwork.LampReturn
