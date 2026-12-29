import SignatureSymbol
import Cosmological
import Mathlib.Data.Real.StarOrdered

/-!
# Failure on actual wave functionals

At a fixed configuration a centered affine test kills every multiplication
term while retaining its prescribed first derivative. Thus a discrepancy
of the vector fields survives arbitrary polynomial potentials, including
the determinant term, and arbitrary order-zero terms on the right.
-/

noncomputable section
namespace ElectricSignature
open TorusSpace Electric FieldTest

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 550000

section Detection
variable {X : Type} [AddCommGroup X] [Module ℝ X]

def centered (x : X) (ℓ : Module.Dual ℝ X) : Wave X :=
  test (.add (.lin (Complex.ofRealCLM.toLinearMap.comp ℓ) .var) (.const (-(ℓ x : ℂ))))

theorem centered_zero (x : X) (ℓ : Module.Dual ℝ X) : (centered x ℓ).val x = 0 :=
  add_neg_cancel (ℓ x : ℂ)

theorem centered_action (P : Expr X X) (x : X) (ℓ : Module.Dual ℝ X) :
    Complex.I * (momentum P (centered x ℓ)).val x = (ℓ (P.ev x) : ℂ) := by
  change Complex.I * (-Complex.I * (act P (centered x ℓ)).val x) = _
  rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul, centered, act_test,
    Expr.along_add, Expr.along_const, Expr.along_lin, Expr.along_var, Expr.ev_add,
    Expr.ev_const, add_zero]
  rfl

/-- No order-zero correction can change the vector field seen by these tests. -/
theorem detect (P Q S : Expr X X) (V W : Expr X ℂ) (A : ℂ) (x : X)
    (ℓ : Module.Dual ℝ X) (h :
      (withTerm 1 P V (withTerm 1 Q W (centered x ℓ))).val x -
        (withTerm 1 Q W (withTerm 1 P V (centered x ℓ))).val x =
      Complex.I * (momentum S (centered x ℓ)).val x + A * (centered x ℓ).val x) :
    ℓ (S.ev x) = ℓ ((Q.along P).ev x - (P.along Q).ev x) := by
  let B : Expr X X := .const ((Q.along P).ev x - (P.along Q).ev x)
  have e := h
  rw [withTerm_comm, centered_zero, mul_zero, add_zero, mul_zero, add_zero,
    quantum P Q B x rfl, centered_action, centered_action] at e
  exact Complex.ofReal_injective e.symm

end Detection

def coordinate (i a : Index) : Module.Dual ℝ chart.Triad where
  toFun := value i a
  map_add' e u := by
    have add : pick i (e + u) = pick i e + pick i u := by fin_cases i <;> rfl
    rw [value, add, Submodule.coe_add, Pi.add_apply, map_add]
    rfl
  map_smul' r e := by
    have smul : pick i (r • e) = r • pick i e := by fin_cases i <;> rfl
    rw [value, smul, Submodule.coe_smul, Pi.smul_apply, map_smul]
    rfl

abbrev Potential := R → Expr chart.Triad ℂ

def H (M : Mat) (V : Potential) (f : R) := withTerm 1 (normal M f) (V f)

def Identity (M : Mat) (V : Potential) (G : Field) (A : ℂ)
    (f g : R) (e : chart.Triad) (p : Wave chart.Triad) : Prop :=
  (H M V f (H M V g p)).val e - (H M V g (H M V f p)).val e =
    Complex.I * (momentum (chart.spatial (raise G f g)) p).val e + A * p.val e

/-- One of three explicit positive lapse pairs fails, on a centered affine
    test at the constant, nondegenerate identity frame. -/
theorem witness (M : Mat) (V : Potential) (G : Field) (A : Index → ℂ)
    (pos : (atOrigin G).PosDef) :
    ∃ k i a : Index,
      ¬ Identity M V G (A k) 1 (probe k) base (centered base (coordinate i a)) := by
  by_contra! h
  apply no_positive (M := M) _ pos
  refine necessary_entries (G := G) ?_
  intro k i a
  have z := h k i a
  unfold Identity H at z
  have e := detect (X := chart.Triad) (normal M 1) (normal M (probe k))
    (chart.spatial (raise G 1 (probe k))) (V 1) (V (probe k)) (A k) base (coordinate i a) z
  exact e

/-- The spatial tensor and the extra multiplication term may depend on
    the configuration. Only positivity at one point of one field is used. -/
theorem off_shell (M : Mat) (V : Potential) (G : chart.Triad → Field)
    (A : chart.Triad → R → R → ℂ) (pos : (atOrigin (G base)).PosDef) :
    ¬ ∀ (f g : R) (e : chart.Triad) (p : Wave chart.Triad),
      Identity M V (G e) (A e f g) f g e p := by
  intro h
  obtain ⟨k, i, a, ne⟩ := witness M V (G base) (fun k => A base 1 (probe k)) pos
  exact ne (h 1 (probe k) base (centered base (coordinate i a)))

/-- The structure tensor used in the original electric algebra. -/
def electric (e : chart.Triad) : Field := Matrix.of (chart.metric e)

theorem reversed_shift (f g : R) (e : chart.Triad) :
    raise (electric e) f g = -chart.shift f g e := by
  funext a
  rw [Pi.neg_apply, chart.structure_function, raise, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro b _
  rw [electric, Matrix.of_apply, ← mul_neg, neg_sub]

theorem base_metric : atOrigin (electric base) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [atOrigin, electric, Chart.metric, base, unit, uniform, axis]

/-- Keep the original spatial generator and reverse just the HH shift.
    No real internal mixing and polynomial potential achieve this. -/
theorem no_reversal (M : Mat) (V : Potential) :
    ¬ ∀ (f g : R) (e : chart.Triad) (p : Wave chart.Triad),
      (H M V f (H M V g p)).val e - (H M V g (H M V f p)).val e =
        Complex.I * (momentum (chart.spatial (-chart.shift f g e)) p).val e := by
  intro h
  apply off_shell M V electric (fun _ _ _ => 0) (by
    rw [base_metric]
    exact Matrix.PosDef.one)
  intro f g e p
  rw [Identity, reversed_shift, zero_mul, add_zero]
  exact h f g e p

#print axioms reversed_shift
#print axioms base_metric
#print axioms no_reversal
#print axioms centered_action
#print axioms detect
#print axioms witness
#print axioms off_shell
end ElectricSignature
