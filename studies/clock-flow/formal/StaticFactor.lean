import ClockFlow.StaticBranch
import Mathlib.Data.Matrix.Basis
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-! A finite symmetry-respecting family cannot select a proper
tensor factor from a commuting state and constraint. A factor is
specified as a concrete complex matrix algebra with scalar center. -/
noncomputable section
namespace ClockFlow.Static
open Matrix Finset
variable {I S : Type*} [Fintype I] [DecidableEq I]

abbrev Lab (I : Type*) [Fintype I] [DecidableEq I] := Subalgebra ℂ (Matrix I I ℂ)

structure Factor (B : Lab I) : Prop where
  adj : ∀ X ∈ B, Xᴴ ∈ B
  center : ∀ X ∈ B, (∀ Y ∈ B, X * Y = Y * X) → ∃ z : ℂ, X = z • (1 : Matrix I I ℂ)

structure Projects (Q : Kernel I) (B : Lab I) : Prop where
  range : ∀ X : Matrix I I ℂ, Matrix.of (branch Q X) ∈ B
  fixes : ∀ X ∈ B, ∀ i j, branch Q X i j = X i j

def ContainsUnits (B : Lab I) :=
  ∀ X ∈ B, ∀ i j, i ≠ j → X i j ≠ 0 → Matrix.single i j 1 ∈ B

theorem column (Q : Kernel I) (i j a c : I) :
    branch Q (Matrix.single i j 1) a c = Q a i c j := by
  unfold branch
  rw [sum_eq_single i]
  · rw [sum_eq_single j]
    · simp
    · intro d _ h
      rw [single_apply_of_col_ne i i (Ne.symm h),mul_zero]
    · simp
  · intro b _ h
    exact sum_eq_zero fun d _ => by rw [single_apply_of_row_ne (Ne.symm h),mul_zero]
  · simp

theorem contains [Fintype S] {Q : S → Kernel I} (h : Fits Q 0)
    (s : S) {B : Lab I} (p : Projects (Q s) B) : ContainsUnits B := by
  intro X hx i j ne live
  have h₁ : Q s i i j j = 1 := by
    apply mul_right_cancel₀ live
    rw [one_mul, ← coherences h s X ne,p.fixes X hx]
  have h₂ : Matrix.of (branch (Q s) (Matrix.single i j 1)) = Matrix.single i j 1 := by
    ext a c
    rw [Matrix.of_apply, column]
    by_cases d : i = a ∧ j = c
    · obtain ⟨rfl,rfl⟩ := d
      rw [single_apply_same,h₁]
    rw [single_apply_of_ne _ _ _ _ _ d]
    exact selection h s (by unfold Aligned; grind)
  exact h₂ ▸ p.range (Matrix.single i j 1)

variable {B : Lab I} {i j k : I}

theorem reverse_unit (g : Factor B) (h : Matrix.single i j 1 ∈ B) :
    Matrix.single j i 1 ∈ B := by simpa using g.adj _ h

theorem compose_unit (h : Matrix.single i j 1 ∈ B) (r : Matrix.single j k 1 ∈ B) :
    Matrix.single i k 1 ∈ B := by
  simpa only [single_mul_single_same,one_mul] using B.mul_mem h r

theorem component (B : Lab I) (g : Factor B) (h : ContainsUnits B)
    (start : Matrix.single i i 1 ∈ B) (j : I) : Matrix.single i j 1 ∈ B := by
  classical
  let b (k : I) : ℂ := if Matrix.single i k 1 ∈ B then 1 else 0
  have own : b i = 1 := if_pos start
  have mem : diagonal b ∈ B := by
    rw [matrix_eq_sum_single (diagonal b)]
    refine B.sum_mem fun k _ => B.sum_mem fun l _ => ?_
    rw [diagonal_apply]
    by_cases kl : k = l
    · subst l
      simp only [if_true,b]
      split_ifs with e
      · exact compose_unit (reverse_unit g e) e
      simp
    simp [kl]
  have central (Y) (hy : Y ∈ B) : diagonal b * Y = Y * diagonal b := by
    ext k l
    rw [diagonal_mul,mul_diagonal,mul_comm]
    by_cases kl : k = l
    · rw [kl]
    by_cases z : Y k l = 0
    · rw [z,zero_mul,zero_mul]
    have e := h Y hy k l kl z
    have iff : Matrix.single i k 1 ∈ B ↔ Matrix.single i l 1 ∈ B :=
      ⟨fun w => compose_unit w e, fun w => compose_unit w (reverse_unit g e)⟩
    simp only [b,iff]
  obtain ⟨z,hz⟩ := g.center _ mem central
  have all (k) : b k = z := by
    have w := congrArg (fun A : Matrix I I ℂ => A k k) hz
    simpa using w
  have one : b j = 1 := (all j).trans ((all i).symm.trans own)
  by_contra bad
  simp [b,bad] at one

theorem factor_choice (g : Factor B) (h : ContainsUnits B) :
    (∀ X ∈ B, ∃ z : ℂ, X = z • (1 : Matrix I I ℂ)) ∨ B = ⊤ := by
  by_cases d : ∀ X ∈ B, Diagonal X
  · left
    have diag (X) (hx : X ∈ B) : X = diagonal (fun i => X i i) := by
      ext i j
      by_cases u : i=j
      · simp [u]
      rw [diagonal_apply_ne _ u,d X hx i j u]
    intro X hx
    apply g.center X hx
    intro Y hy
    rw [diag X hx,diag Y hy]
    ext i j
    by_cases u : i=j
    · simp [u,mul_comm]
    simp [u]
  right
  unfold Diagonal at d
  push Not at d
  obtain ⟨X,hx,i,j,ne,w⟩ := d
  have e := h X hx i j ne w
  have all := component B g h (compose_unit e (reverse_unit g e))
  apply top_unique
  intro Y _
  rw [matrix_eq_sum_single Y]
  refine B.sum_mem fun k _ => B.sum_mem fun l _ => ?_
  simpa only [smul_single,smul_eq_mul,mul_one] using
    B.smul_mem (compose_unit (reverse_unit g (all k)) (all l)) (Y k l)

theorem no_lab [Fintype S] {Q : S → Kernel I} (h : Fits Q 0) (s : S)
    (p : Projects (Q s) B) (g : Factor B)
    (proper : B ≠ ⊤) (X) (hx : X ∈ B) :
    ∃ z : ℂ, X = z • (1 : Matrix I I ℂ) :=
  (factor_choice g (contains h s p)).resolve_right proper X hx

end ClockFlow.Static
