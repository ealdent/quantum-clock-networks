import Formal.ClockEnergyShellMatch

/-!
Compare two arbitrary local phase conventions. For a pure
product input, the absolute probability change contributed
by the sector is bounded by the population outside it.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.EnergyShell
open Readout Resonance Register Offset Apparatus Grouped

open Selection Witness BinaryStates
open scoped ComplexConjugate
variable {X Y K Z I : Type} [Fintype X] [Fintype Y] [Fintype K] [Fintype Z] [Fintype I]
variable {T : Operator Z} {u v : Z → ℂ} {φ ψ : K → ℂ}
variable {L : X → K} {R : Y → K} {a : X → ℂ} {b : Y → ℂ}
variable {M : Operator (X × Y)} {ρ : Mat (X × Y)}

def spill (D : Z → Prop) (v : Z → ℂ) := weight (part (fun z => ¬ D z) v)

theorem partition (D : Z → Prop) (v : Z → ℂ) :
    weight (part D v) + spill D v = weight v := by
  rw [spill,weight,weight,← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  by_cases a : D z <;> simp [part,a]

omit [Fintype K] in
theorem remains (D : X × Y → Prop) (L : X → K) (p : UnitPhases φ) (v : X × Y → ℂ) :
    weight (part D (change L φ v)) = weight (part D v) := by
  refine sum_congr rfl fun z _ => ?_
  by_cases a : D z <;> simp [part,a,change,Complex.normSq_eq_norm_sq,p _]

omit [Fintype K] in
theorem sectors (L : X → K) (R : Y → K) (a : X → ℂ) (b : Y → ℂ)
    (i j : K) (k : i ≠ j) : dot (block L R a b i) (block L R a b j) = 0 := by
  rw [block,block,dot_product,orthogonal L _ _ _ k,zero_mul]

theorem pure (L : X → K) (R : Y → K) (a : X → ℂ) (b : Y → ℂ)
    (g : Effect M) (p : UnitPhases φ) (q : UnitPhases ψ) :
    |mean M (part (aligned L R) (change L φ (Apparatus.product a b))) -
      mean M (part (aligned L R) (change L ψ (Apparatus.product a b)))| ≤
        spill (aligned L R) (Apparatus.product a b) := by
  rw [same,same,eq_sub_of_add_eq' (partition _ _),mass,mass_product,
    ← total L a,← total R b]
  exact cap g (fun _ => weight_nn _) (fun _ => weight_nn _)
    (fun _ => mass_product ..) (sectors L R a b) p q

omit [Fintype K] in
theorem outside (D : X × Y → Prop) (L : X → K) (v : X × Y → ℂ)
    (g : Effect M) (p : UnitPhases φ) (q : UnitPhases ψ) :
    |mean M (part (fun z => ¬ D z) (change L φ v)) -
      mean M (part (fun z => ¬ D z) (change L ψ v))| ≤ spill D v := by
  have a (χ : K → ℂ) (h : UnitPhases χ) :
      mean M (part (fun z => ¬ D z) (change L χ v)) ≤ spill D v :=
    (g.upper _).trans_eq (remains _ _ h _)
  rw [abs_le]
  constructor <;> linarith only [a φ p,a ψ q,g.lower (part (fun z => ¬ D z) (change L φ v)),
    g.lower (part (fun z => ¬ D z) (change L ψ v))]

end ClockNetwork.EnergyShell
