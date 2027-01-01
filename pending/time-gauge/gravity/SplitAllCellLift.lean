import SplitMomentCell

/-! # Comparing arbitrary finite ordered products of word expansions -/
noncomputable section
namespace ADM.Split.Moment
open SplitLimit SplitWick SplitADM Cost
open Wave.Cube (Frequency side)
open Grid (gram)
open Cloud (S t Word ordered)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

attribute [local irreducible] kinetic potential

variable {ι A B : Type} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]

/-- The two word assignments may differ, for example when the reference
retains only the degree-ten words of each block. -/
def combine (U : List ι → A) (P : Block ι) : A :=
  ∑ i ∈ P.terms, (P.c i : ℂ) • U (P.w i)

private theorem combine_bound (U : List ι → A) (V : List ι → B)
    (L : A →ₗ[ℂ] ℂ) (R : B →ₗ[ℂ] ℂ)
    {P : Block ι} {p : List ι → Prop} (hp : P.On p) (w : List ι → ℝ) (D : ℝ)
    (h : ∀ l, p l → ‖L (U l) - R (V l)‖ ≤ D * w l) :
    ‖L (combine U P) - R (combine V P)‖ ≤ D * weighted P w := by
  simp only [combine,map_sum,map_smul,smul_eq_mul,←Finset.sum_sub_distrib,
    ←mul_sub,weighted,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  by_cases he : P.c i = 0
  · simp [he]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_left_comm D]
  exact mul_le_mul_of_nonneg_left (h _ (hp i hi he)) (abs_nonneg _)

/-- A product of bounds depending on individual letters' lists can be
summed separately over the k blocks, preserving their operator order. -/
theorem lift_ordered {k : ℕ} (U : List ι → A) (V : List ι → B)
    (L : A →ₗ[ℂ] ℂ) (R : B →ₗ[ℂ] ℂ)
    (P : Fin k → Block ι) (p : Fin k → List ι → Prop) (hp : ∀ i, (P i).On (p i))
    (w : Fin k → List ι → ℝ) (D : ℝ)
    (h : ∀ l : Fin k → List ι, (∀ i, p i (l i)) →
      ‖L (List.ofFn fun i => U (l i)).prod - R (List.ofFn fun i => V (l i)).prod‖ ≤
        D * ∏ i, w i (l i)) :
    ‖L (List.ofFn fun i => combine U (P i)).prod -
      R (List.ofFn fun i => combine V (P i)).prod‖ ≤ D * ∏ i, weighted (P i) (w i) := by
  induction k generalizing L R D with
  | zero => simpa using h Fin.elim0 (fun i => Fin.elim0 i)
  | succ k ih =>
    let A' := (List.ofFn fun i : Fin k => combine U (P i.succ)).prod
    let B' := (List.ofFn fun i : Fin k => combine V (P i.succ)).prod
    rw [List.ofFn_succ,List.ofFn_succ,List.prod_cons,List.prod_cons,Fin.prod_univ_succ,
      mul_comm (weighted (P 0) _),←mul_assoc]
    refine combine_bound U V (L.comp (LinearMap.mulRight ℂ A')) (R.comp (LinearMap.mulRight ℂ B'))
      (hp 0) (w 0) _ ?_
    intro a ha
    rw [mul_right_comm D]
    refine ih (L.comp (LinearMap.mulLeft ℂ (U a))) (R.comp (LinearMap.mulLeft ℂ (V a)))
      (fun i => P i.succ) (fun i => p i.succ) (fun i => hp i.succ) (fun i => w i.succ) _ ?_
    intro l hl
    have hx := h (Fin.cons a l) (Fin.forall_fin_succ.mpr ⟨ha,fun i => hl i⟩)
    simpa only [List.ofFn_succ,List.prod_cons,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,
      mul_assoc,LinearMap.comp_apply,LinearMap.mulLeft_apply] using hx

#print axioms lift_ordered
end ADM.Split.Moment
