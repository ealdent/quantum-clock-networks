import Formal.ClockOnsetReadings

/-!
At most 1491 labels suffice to witness any discrepancy in a designated earlier interval. The clock schedule works for arbitrary fixed record measurements and every admissible input pair.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Onset
open Readout Resonance Register Offset Apparatus Grouped

open FiniteDial Spectrum Stationary Reservoir
variable {X A L : Type} [Fintype X] [Fintype A]
variable {a b h x y : ℝ}
variable {F K : Operator X} {M : L → Operator X} {R : Rule levels a A}

def Reveals (R : Rule levels a A) (F : Operator X) (B : Bands K levels)
    (b x y : ℝ) (M : L → Operator X) (T : A × L → Operator (X × Fin 28)) :=
  ∀ (e f : ℝ) (v w : X → ℂ), Eigen F e v → Eigen F f w → ∀ i t,
    mean (M i) (flow B a b t v) ≠ mean (M i) (flow B a b t w) →
      ∃ k, Earlier R x y k ∧ mean (T (k,i)) (mark B v) ≠ mean (T (k,i)) (mark B w)

theorem probe (B : Bands K levels) (b : ℝ) (f : SymmetricOp F) (s : SymmetricOp K)
    (c : Commute F K) (j : a ≠ 0) (w : x < y) (t : ℝ) :
    ∃ (A : Type) (_ : Fintype A) (R : Rule levels a A) (h : ℝ),
      Fintype.card A ≤ 1491 ∧ Function.Injective R.time ∧ 0 < h ∧ Grid R x y h ∧
      (∃ k, R.time k = t ∧ 1/555770 ≤ R.prob k) ∧
      ∀ (L : Type) [Fintype L] (M : L → Operator X), POVM M →
        ∃ T : A × L → Operator (X × Fin 28), POVM T ∧
          (∀ z, Commute (Stationary.joint F K levels a) (T z)) ∧
          Reports R F B b M T ∧ Reveals R F B b x y M T := by
  obtain ⟨V,g,R,h,v,l,p,d,r⟩ := schedule j w t
  refine ⟨V,g,R,h,v,l,p,d,r,?_⟩
  intro L inst M m
  obtain ⟨T,z,u,q⟩ := R.sample_joint b B f s c m
  have o : Reports R F B b M T := q
  refine ⟨T,z,u,o,?_⟩
  intro e i v w n k y t r
  by_contra! b'
  exact r (o.forces d (m.1 y).1 n k b' t)

end ClockNetwork.Onset
