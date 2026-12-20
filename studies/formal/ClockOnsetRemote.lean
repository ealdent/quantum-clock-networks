import Formal.ClockOnsetAccept

/-!
Use one conserved measurement for every normalized input in
any free-energy sector. For each output, a binary event entirely
below the cutoff retains a fixed fraction of its target contrast.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Onset
open Readout Resonance Register Offset Apparatus Grouped

open FiniteDial Spectrum Storage Density
open scoped ComplexConjugate
namespace Past
variable {A Y : Type} [Fintype A] [Fintype Y] {a t z : ℝ}
open Stationary Reservoir Arrangement
variable {X : Type} [Fintype X] {F K : Operator X} (B : Bands K levels) (b : ℝ)

theorem remote (f : SymmetricOp F) (g : SymmetricOp K)
    (c : Commute F K) (h : a ≠ 0) (v : z ≤ t) :
    ∃ (A : Type) (_ : Fintype A) (R : Rule levels a A) (s : ℝ) (o : A),
      Fintype.card A ≤ 1491 ∧ Function.Injective R.time ∧ s ≤ z ∧ R.time o = t ∧
      R.prob o = 1/1490 ∧ (∀ i, i ≠ o → R.time i < z) ∧
      ∀ (L : Type) [Fintype L] (M : L → Operator X), POVM M →
        ∃ T : A × L → Operator (X × Fin 28), POVM T ∧
          (∀ i, Commute (Stationary.joint F K levels a) (T i)) ∧ Reports R F B b M T ∧
          ∀ (e e' : ℝ) (u w : X → ℂ), Eigen F e u → Eigen F e' w →
            weight u = 1 → weight w = 1 → ∀ k,
              accepted R s z k T (mark B u) - accepted R s z k T (mark B w) =
                (mean (M k) (flow B a b t u) - mean (M k) (flow B a b t w)) / 1490 := by
  obtain ⟨A,Y,p,q,P,l⟩ := arrange h v
  refine ⟨_,_,P.rule,P.split,.inr none,l,P.unique,P.sep,P.anchor.1,P.anchor.2,P.past,?_⟩
  intro L inst M m
  obtain ⟨T,r,d,o⟩ := P.rule.sample_joint b B f g c m
  have j : Reports P.rule F B b M T := o
  refine ⟨T,r,d,j,?_⟩
  intro e e' u w p q n n' k
  rw [count_accept _ P.sep g m j p n,count_accept _ P.sep g m j q n']
  exact bias P.rule P.split (fun i => j _ _ p i k) (fun i => j _ _ q i k)
    (fun _ => P.read) (clock_frequency B (m.1 k).1 u a b) (clock_frequency B (m.1 k).1 w a b)

end Past

end ClockNetwork.Onset
