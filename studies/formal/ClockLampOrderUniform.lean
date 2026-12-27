import Formal.ClockLampOrderFraction
import Formal.ClockLampOrderFlow

/-!
The labels are matched by identity. Choose an arbitrary effect
for each label, including the extra ones. One schedule works
simultaneously for every such test and every normalized input.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampOrder
open Readout Resonance Register Offset Apparatus Grouped

open LampLimit LampFrame PhaseCode FiniteDial Spectrum Arithmetic Storage Density
open scoped ComplexConjugate
open Onset Past LampOrbit Stationary Reservoir
variable {A Y : Type} [Fintype A] [Fintype Y] {a ε : ℝ}
variable {D : Rule levels a (A ⊕ Y)} {p : Pattern A (Fin 28)}
variable {X L : Type} [Fintype X] {F K : Operator X} {u : X → ℂ}
variable {R : Rule levels a A} {B : Bands K levels} {b f : ℝ}

def probability (R : Rule levels a A) (B : Bands K levels) (b : ℝ)
    (u : X → ℂ) (N : A → Operator X) :=
  ∑ k, R.prob k * mean (N k) (Stationary.flow B a b (R.time k) u)

theorem uniform (q : Copy (phases R) ε D) (e : 0 < ε) (s : SymmetricOp K)
    (N : A ⊕ Y → Operator X) (n : ∀ k, Effect (N k)) (h : weight u = 1) :
    |probability D B b u N - probability R B b u (fun i => N (.inl i))| ≤ tolerance ε := by
  have c (i : A ⊕ Y) (t : ℝ) : mean (N i) (Stationary.flow B a b t u) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(n i).lower _,(n i).upper _ |>.trans_eq ((constant_weight B a b s _ _).trans h)⟩
  exact compare q e
    (fun k => mean (N (.inl k)) (Stationary.flow B a b (R.time k) u))
    (fun i => mean (N i) (Stationary.flow B a b (D.time i) u))
    (fun _ => c _ _) (fun _ => c _ _)
    (fun i => conditional B s (n _) b h e (q.approx i))

def total (T : A × L → Operator (X × Fin 28)) (u : X → ℂ)
    (B : Bands K levels) (S : A → Finset L) :=
  ∑ k, ∑ i ∈ S k, mean (T (k,i)) (mark B u)

theorem measure {M : L → Operator X} {T : A × L → Operator (X × Fin 28)}
    (t : Reports R F B b M T) (g : Eigen F f u) (S : A → Finset L) :
    LampOrder.total T u B S = probability R B b u (fun k => ∑ i ∈ S k, M i) := by
  simp only [LampOrder.total,probability,Monitor.mean_sum,t _ _ g,mul_sum]

theorem variation [Fintype L] {M : L → Operator X}
    {T : A × L → Operator (X × Fin 28)} {U : (A ⊕ Y) × L → Operator (X × Fin 28)}
    (q : Copy (phases R) ε D) (e : 0 < ε) (s : SymmetricOp K) (m : POVM M)
    (t : Reports R F B b M T) (v : Reports D F B b M U) (g : Eigen F f u) (h : weight u = 1)
    (S : A ⊕ Y → Finset L) :
    |LampOrder.total U u B S - LampOrder.total T u B (fun i => S (.inl i))| ≤ tolerance ε := by
  rw [measure v g,measure t g]
  exact uniform q e s _ (fun i => Monitor.grouped_effect M (S i) m.1 m.2) h

end ClockNetwork.LampOrder
