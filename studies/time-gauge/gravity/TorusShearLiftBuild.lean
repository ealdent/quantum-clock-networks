import TorusShearLiftTrace
import TorusShearLiftJacobi

/-! # Generation using only the metric, its determinant and the ordinary normal -/
noncomputable section
namespace ADM.Quantum.ShearLift
open TorusSpace Wheeler HJ NormalField
open NormalField.Erase (X base read_X X_at)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2650
set_option maxHeartbeats 1050000

variable {A B : Tensor R} {z : Q}

open Forced (selector selector_sym)
open NormalField.Erase (push push_label)

variable {D : Type*} [AddCommGroup D] [Module ℂ D]
  {ρ : Positions D} {K F : Op D} {Q₀ : Tensor R → Op D}

/-- Partial readings. The half double commutator is required for represented
pairs. There is no hypothesis about which inverse readings act. -/
structure MetricRule (ρ : Positions D) (K F : Op D) (Q₀ : Tensor R → Op D) : Prop where
  det : ρ.acts (ofLabel (ADM.det metric.q)) F
  q : ∀ A, ρ.acts (ofLabel (position A)) (Q₀ A)
  principal : ∀ {p : L} {U : Op D}, ρ.acts (ofLabel p) U →
    ∀ x, ρ.differentiates K U p x

theorem actual_rule (u : Interaction) (Λ : ℝ) :
    MetricRule wavePositions (H u Λ 1) (mult (det metric.q)) (fun A => mult (position A)) := by
  refine ⟨wave_position _,fun _ => wave_position _,?_⟩
  intro p U h x
  rw [wavePositions.single h (wave_position p)]
  exact wave_differentiates _ _ _ _

def densityOp (K : Op D) (Q₀ : Tensor R → Op D) (A : Tensor R) : Op D :=
  ∑ i, ∑ j,
    (move (rate K (Q₀ (A i j • selector (i+1) (j+2)))) (Q₀ (selector (i+2) (j+1))) -
     move (rate K (Q₀ (A i j • selector (i+1) (j+1)))) (Q₀ (selector (i+2) (j+2))))

def inverseOp (K : Op D) (Q₀ : Tensor R → Op D) (A : Tensor R) : Op D :=
  (-4/5:ℂ) • ∑ i, ∑ j,
    move (rate K (densityOp K Q₀ (selector i j)))
      (move (rate K (densityOp K Q₀ A)) (Q₀ (selector i j)))

def build (K F : Op D) (Q₀ : Tensor R → Op D) (A : Tensor R) : Op D :=
  generate K F (inverseOp K Q₀ A) (densityOp K Q₀ A)

private theorem acts_sum {x : I → Integrated} {T : I → Op D}
    (h : ∀ i, ρ.acts (x i) (T i)) : ρ.acts (∑ i, x i) (∑ i, T i) := by
  rw [Fin.sum_univ_three,Fin.sum_univ_three]
  exact ρ.add (ρ.add (h 0) (h 1)) (h 2)

private theorem acts_sub {x y : Integrated} {U V : Op D} (h : ρ.acts x U)
    (g : ρ.acts y V) : ρ.acts (x-y) (U-V) := by
  have e := ρ.add h (ρ.scale (-1) g)
  have neg : x + (-1:ℝ) • y = x-y := by
    apply Subtype.ext
    funext z
    change x.val z + (-1:ℝ) * y.val z = x.val z - y.val z
    ring
  rwa [neg,Complex.ofReal_neg,Complex.ofReal_one,neg_one_smul ℂ V,← sub_eq_add_neg] at e

namespace MetricRule
variable (m : MetricRule ρ K F Q₀)
include m

theorem stepActs {p : L} {U V : Op D} {x : Integrated}
    (h : ρ.acts (ofLabel p) U) (g : ρ.acts x V) :
    ρ.acts (push p x) (move (rate K U) V) := by
  rw [rate,smul_move]
  exact m.principal h x V g

theorem densityActs (A : Tensor R) :
    ρ.acts (ofLabel (density A)) (densityOp K Q₀ A) := by
  rw [assemble_density,densityOp]
  refine acts_sum fun i => acts_sum fun j => ?_
  exact acts_sub (m.stepActs (m.q _) (m.q _)) (m.stepActs (m.q _) (m.q _))

theorem inverseActs (hA : ADM.Sym A) :
    ρ.acts (ofLabel (inverse A)) (inverseOp K Q₀ A) := by
  rw [assemble_inverse hA,inverseOp]
  have e : (-4/5:ℂ) = ((-4/5:ℝ):ℂ) := by push_cast; rfl
  rw [e]
  refine ρ.scale _ (acts_sum fun i => acts_sum fun j => ?_)
  exact m.stepActs (m.densityActs _) (m.stepActs (m.densityActs _) (m.q _))

theorem tests (hA : ADM.Sym A) (x : Integrated) :
    Tests ρ K F (inverseOp K Q₀ A) (densityOp K Q₀ A) A x := by
  have f : ρ.acts (ofLabel squareDensity) F := by rw [det_position]; exact m.det
  exact ⟨m.principal f _,m.principal (m.inverseActs hA) _,m.principal f _,
    m.principal (m.inverseActs hA) _,m.principal (m.densityActs A) _⟩

theorem action (hA : ADM.Sym A) {a : L} {Y : Op D} (h : ρ.acts (ofLabel a) Y) :
    ρ.acts (ofLabel ((shiftA A).S a)) (move (build K F Q₀ A) Y) :=
  (m.tests hA _).action hA h

theorem position_rate (hA : ADM.Sym A) (B : Tensor R) :
    move (build K F Q₀ A) (Q₀ B) = (avg (pair B A):ℂ) • (1 : Op D) :=
  (m.tests hA _).position hA (m.q B)

end MetricRule

/-- The explicit metric-only expression already *is* the translation derivation
on the contact prescription for the ordinary Einstein normal. -/
theorem actual_build (u : Interaction) (Λ : ℝ) (hA : ADM.Sym A) :
    build (H u Λ 1) (mult (det metric.q)) (fun B => mult (position B)) A =
      Calculus.D (shiftA A) := by
  have m := actual_rule u Λ
  rw [build,wavePositions.single (m.inverseActs hA) (wave_position _),
    wavePositions.single (m.densityActs A) (wave_position _),
    ← HJ.mult_eq det_position]
  exact momentum_eq _ _ hA

#print axioms actual_rule
#print axioms MetricRule.densityActs
#print axioms MetricRule.inverseActs
#print axioms MetricRule.action
#print axioms MetricRule.position_rate
#print axioms actual_build

end ADM.Quantum.ShearLift
