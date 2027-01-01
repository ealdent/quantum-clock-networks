import ClockFlow.CalibrateWeights

/-! A second stationary density is constant within each energy block
and zero across different blocks. -/
noncomputable section
namespace ClockFlow.Conserving
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {U V A B X Y Q : Operator I} {K L : Type*} {D : K → Operator I} {H : L → Operator I}
variable {S T : Set (Operator I)} {E F W R : Operator I}
open scoped ComplexOrder
variable {J : Type*} [Fintype J] [DecidableEq J] {M N : Matrix I J ℂ}
open scoped MatrixOrder
variable {P : Type*} {f g : P → Operator I}
open GroundRelation
variable {e : I → ℝ} {x : I → ℂ} {i j : I}

def sameEnergy (e : I → ℝ) : Operator I :=
  Matrix.of fun i j => if e i=e j then 1 else 0

def connectedState (e : I → ℝ) : Operator I :=
  (Fintype.card I : ℂ)⁻¹ • sameEnergy e

omit [DecidableEq I] in
theorem sameEnergy_positive (e : I → ℝ) : (sameEnergy e).PosSemidef := by
  classical
  letI := (Set.finite_range e).fintype
  let c (i : I) : Set.range e := ⟨e i,i,rfl⟩
  let F : Matrix (Set.range e) I ℂ := Matrix.of fun r i => if r=c i then 1 else 0
  have k : sameEnergy e=Fᴴ*F := by
    ext i j : 1
    rw [Matrix.mul_apply,Finset.sum_eq_single (c i)]
    · have h : c i=c j ↔ e i=e j := Subtype.ext_iff
      simp [sameEnergy,F,h]
    · intro r _ n
      simp [F,n]
    simp
  rw [k]
  exact posSemidef_conjTranspose_mul_self _

omit [DecidableEq I] in
theorem connected_density [Nonempty I] (e : I → ℝ) :
    density (connectedState e) := by
  have n : (Fintype.card I : ℂ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  constructor
  · apply (sameEnergy_positive e).smul
    rw [← Complex.ofReal_natCast,← Complex.ofReal_inv]
    exact Complex.nonneg_iff.mpr ⟨by rw [Complex.ofReal_re]; positivity,rfl⟩
  simp [connectedState,sameEnergy,Matrix.trace,n]

omit [DecidableEq I] in
theorem connected_support [Nonempty I] :
    connectedState e i j≠0 ↔ e i=e j := by
  have n : (Fintype.card I : ℂ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  by_cases h : e i=e j <;> simp [connectedState,sameEnergy,h,n]

end ClockFlow.Conserving
