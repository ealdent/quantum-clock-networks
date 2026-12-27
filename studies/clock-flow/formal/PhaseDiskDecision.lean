import ClockFlow.PhaseDiskTight

/-! An exact test for any vector of rejection rates, with the source and all readout operators fixed. -/
noncomputable section
namespace ClockFlow.PhaseDisk
open Matrix Finset Conserving
open Order (archive)
open Tag (complete weight)
open Answer (dot dot_symm dot_scale dot_sum Symmetry)
open Recall (mass dot_max add_score scale_score)
open PhaseLaw (mixture reject)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L D G : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  [Fintype D] [Fintype G] {R A B X Y U V : Operator I}
  {K T : L → Operator I} {z : ℂ} {W : D → Operator I} {a : D → ℂ}
  {F : G → Operator I} {Z : G → D → ℂ}

variable {B₁ B₂ : G → L → Operator I}

def rates (F : G → Operator I) (B₁ B₂ : G → L → Operator I)
    (Z : G → D → ℂ) (W : D → Operator I) (i : G) :=
  dot (mixture (B₁ i) (B₂ i) (Z i) W) (reject (B₁ i) (B₂ i) (F i))

def fit (F : G → Operator I) (B₁ B₂ : G → L → Operator I)
    (R : Operator I) (e : G → ℝ) :=
  ∃ D : Type, ∃ _ : Fintype D, ∃ Z : G → D → ℂ, ∃ W : D → Operator I,
    (∀ d, 0≤W d) ∧ (∑ d, W d=R) ∧ (∀ i d, ‖Z i d‖=1) ∧ rates F B₁ B₂ Z W=e

def contrast (e : G → ℝ) (i : G) := 1-2*e i

omit [DecidableEq L] [Fintype G] in
theorem eq_vector (f : directions F R) (r : GroundRelation.density R)
    (b : ∀ i, complete (B₁ i)) (c : ∀ i, complete (B₂ i))
    (w : ∀ d, 0≤W d) (a : ∑ d, W d=R) (z : ∀ i d, ‖Z i d‖=1) :
    contrast (rates F B₁ B₂ Z W)=vector F Z W := by
  funext i
  rw [contrast,rates,rate (b i) (c i) (f.1 i) w a r (z i),vector]
  ring

omit [DecidableEq L] in
theorem exact (f : directions F R) (r : GroundRelation.density R)
    (s : ∀ i, Commute (F i) R)
    (b : ∀ i, complete (B₁ i)) (c : ∀ i, complete (B₂ i)) (e : G → ℝ) :
    fit F B₁ B₂ R e ↔ size (contrast e) ≤ 1 := by
  constructor
  · rintro ⟨D,inst,Z,W,w,a,z,rfl⟩
    rw [eq_vector f r b c w a z]
    exact bound f r w a z
  intro h
  have w := pieces_positive f s r.1.nonneg h
  have t := add F (contrast e) R
  refine ⟨Bool,inferInstance,signs G,_,w,t,signs_ok,?_⟩
  have a := eq_vector f r b c w t (Z:=signs G) signs_ok
  rw [realize f r s] at a
  funext i
  have y := congrFun a i
  unfold contrast at y ⊢
  linarith

end ClockFlow.PhaseDisk
