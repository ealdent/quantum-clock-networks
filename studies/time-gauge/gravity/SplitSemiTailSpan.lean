import SplitSemiTailBase

/-! # Simultaneous expansion of a real symbol and a quantum operator -/
noncomputable section
namespace ADM.Split.Semi
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
open SplitADM (Slot)
open Repeat (End Fock)
open Moment (CellPoly)
variable {n : ℕ}

/-- Both components are expanded with the same coefficients. The last
index counts absolute coefficient mass with multiplicity. -/
inductive Span (d : ℝ) (x : Config n Slot) (k : ℕ) :
    (Config n Slot → ℝ) → End → ℝ → Prop where
  | single (t : Test n) (ht : t.level ≤ k) : Span d x k t.symbol (t.value d x) 1
  | zero : Span d x k 0 0 0
  | add {p q X Y A B} (a : Span d x k p X A) (b : Span d x k q Y B) :
      Span d x k (p+q) (X+Y) (A+B)
  | smul (c : ℝ) {p X A} (a : Span d x k p X A) :
      Span d x k (c • p) ((c:ℂ) • X) (|c| * A)

variable {d A B : ℝ} {x : Config n Slot} {k l : ℕ} {p q : Config n Slot → ℝ} {X Y : End}

theorem Span.smooth (a : Span d x k p X A) : Smooth p := by
  induction a with
  | single t _ => exact t.smooth
  | zero => exact Smooth.const 0
  | add _ _ h g => exact h.add g
  | smul c _ h => exact h.smul c

theorem Span.estimate (a : Span d x k p X A) (v : CellPoly) (ε : ℝ)
    (h : ∀ t : Test n, t.level ≤ k → t.error d x v < ε) :
    ‖Finite.embed (X v) - (p x:ℂ) • Finite.embed v‖ ≤ A * ε := by
  induction a with
  | single t ht => rw [one_mul]; exact (h t ht).le
  | zero => simp
  | add _ _ ih ik =>
    rw [LinearMap.add_apply,map_add,Pi.add_apply,Complex.ofReal_add,add_smul,
      add_sub_add_comm,add_mul]
    exact (norm_add_le _ _).trans (add_le_add ih ik)
  | smul c _ ih =>
    rw [LinearMap.smul_apply,map_smul,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,
      mul_smul,←smul_sub,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (abs_nonneg c)

theorem Span.mul (a : Span d x k p X A) (b : Span d x l q Y B) :
    Span d x (max k l + 1) (p*q) (X*Y) (A*B) := by
  induction a with
  | zero => rw [zero_mul,zero_mul,zero_mul]; exact .zero
  | add _ _ ih ik => rw [add_mul,add_mul,add_mul]; exact ih.add ik
  | smul c _ ih => rw [smul_mul_assoc,smul_mul_assoc,mul_assoc]; exact ih.smul c
  | single t ht =>
    induction b with
    | zero => rw [mul_zero,mul_zero,mul_zero]; exact .zero
    | add _ _ ih ik => rw [mul_add,mul_add,mul_add]; exact ih.add ik
    | smul c _ ih =>
      rw [mul_smul_comm,mul_smul_comm,mul_left_comm _ |c|]
      exact ih.smul c
    | single u hu =>
      rw [one_mul]
      exact .single (.mul t u) (Nat.add_le_add_right (max_le_max ht hu) 1)

private theorem D_add_left (d : ℝ) (X Y Z : End) :
    Test.D d (X+Y) Z = Test.D d X Z + Test.D d Y Z := by
  simp only [Test.D,add_mul,mul_add,add_sub_add_comm,smul_add]

private theorem D_add_right (d : ℝ) (X Y Z : End) :
    Test.D d X (Y+Z) = Test.D d X Y + Test.D d X Z := by
  simp only [Test.D,add_mul,mul_add,add_sub_add_comm,smul_add]

private theorem D_smul_left (d : ℝ) (c : ℂ) (X Y : End) :
    Test.D d (c • X) Y = c • Test.D d X Y := by
  simp only [Test.D,smul_mul_assoc,mul_smul_comm]
  rw [smul_comm c,smul_sub c]

private theorem D_smul_right (d : ℝ) (c : ℂ) (X Y : End) :
    Test.D d X (c • Y) = c • Test.D d X Y := by
  simp only [Test.D,smul_mul_assoc,mul_smul_comm]
  rw [smul_comm c,smul_sub c]

theorem Span.pair (a : Span d x k p X A) (b : Span d x l q Y B) :
    Span d x (max k l + 1) (poisson p q) (Test.D d X Y) (A*B) := by
  induction a with
  | zero =>
    rw [show poisson 0 q = 0 from poisson_const_left 0 q]
    simpa only [Test.D,zero_mul,mul_zero,sub_zero,smul_zero] using
      (Span.zero (d:=d) (x:=x) (k:=max k l + 1))
  | add h g ih ik =>
    rw [poisson_add_left h.smooth g.smooth,D_add_left,add_mul]
    exact ih.add ik
  | smul c h ih =>
    rw [poisson_smul_left c h.smooth,D_smul_left,mul_assoc]
    exact ih.smul c
  | single t ht =>
    induction b with
    | zero =>
      rw [show poisson t.symbol 0 = 0 from poisson_const_right 0 t.symbol]
      simpa only [Test.D,zero_mul,mul_zero,sub_zero,smul_zero] using
        (Span.zero (d:=d) (x:=x) (k:=max k l + 1))
    | add h g ih ik =>
      rw [poisson_add_right h.smooth g.smooth,D_add_right,mul_add]
      exact ih.add ik
    | smul c h ih =>
      rw [poisson_smul_right c h.smooth,D_smul_right,mul_left_comm _ |c|]
      exact ih.smul c
    | single u hu =>
      rw [one_mul]
      exact .single (.pair t u) (Nat.add_le_add_right (max_le_max ht hu) 1)

#print axioms Span
#print axioms Span.smooth
#print axioms Span.estimate
#print axioms Span.mul
#print axioms Span.pair
end ADM.Split.Semi
