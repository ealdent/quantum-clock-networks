import SplitPeakCreate

/-! # A strictly positive and site-independent kinetic vacuum variance -/
noncomputable section
namespace ADM.Split.Peak
open SplitLimit SplitWick SplitADM MvPolynomial
open Grid (gram)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

def tracePoint (i : Slot) : ℂ := if i.1 = i.2 then 1 else 0

private theorem eval_matrix (b : Bool) (i j : I) :
    eval tracePoint (matrix b i j) = if i = j then (if b then Complex.I else 1) else 0 := by
  rw [matrix,half_poly,map_mul,eval_C,map_add]
  simp only [letter,smul_eq_C_mul,map_mul,eval_X,eval_C,tracePoint]
  by_cases h : i = j
  · subst j
    simp only [if_true]
    ring
  simp [h,Ne.symm h]

/-- At the diagonal creation direction the fields are Q = identity and
P = i times identity. The determinant and DeWitt contraction give 3/2. -/
theorem created_trace : eval tracePoint created = 3/2 := by
  simp only [created,kineticNum,det,pair,both,half_poly,map_mul,map_add,map_sub,map_pow,map_sum,
    eval_C,eval_matrix]
  have h₀ : (2 : I) ≠ 0 := by decide
  have h₁ : (2 : I) ≠ 1 := by decide
  norm_num [Fin.sum_univ_three,Complex.I_sq,h₀,h₁,Ne.symm h₀,Ne.symm h₁]
  ring_nf
  norm_num [Complex.I_sq]

theorem created_ne : created ≠ 0 := by
  intro h
  have e := created_trace
  rw [h,map_zero] at e
  norm_num at e

private theorem square {n : ℕ} (s : Site n) (P : Chart n Slot)
    (h : P.wick (F n) 1 = rename (Prod.mk s) created) :
    gram 1 ((P.wick (F n) * P.wick (F n)) 1) = ((gram created created).re : ℂ) := by
  have hinj : Function.Injective (Prod.mk s : Slot → Site n × Slot) :=
    fun _ _ e => congrArg Prod.snd e
  rw [Module.End.mul_apply,←symmetric,h,gram_rename hinj]
  exact (Complex.conj_eq_iff_re.mp (Grid.gram_symm _ _)).symm

private theorem centered {n : ℕ} (P : Chart n Slot)
    (h : P.On (fun l => l.length = 10)) : gram 1 (P.wick (F n) 1) = 0 := by
  rw [Block.wick,Wave.gram_sum]
  apply Finset.sum_eq_zero
  intro i hi
  by_cases hc : P.c i = 0
  · simp [hc]
  have hw := h i hi hc
  cases he : P.w i with
  | nil => simp [he] at hw
  | cons a l =>
    rw [F,Grid.apply_cons,pderiv_one,map_zero,smul_zero,add_zero,Grid.gram_smul_right,
      ←Grid.gram_lower,pderiv_one]
    simp [gram]

attribute [local irreducible] kinetic

theorem kinetic_centered (n : ℕ) (s : Site n) :
    gram 1 ((expand n kinetic s).wick (F n) 1) = 0 :=
  centered _ ((kinetic_support n s).mono fun _ h => h.1)

theorem kinetic_variance :
    ∃ V : ℝ, 0 < V ∧ ∀ n (s : Site n),
      gram 1 (((expand n kinetic s).wick (F n) * (expand n kinetic s).wick (F n)) 1) = (V:ℂ) := by
  exact ⟨(gram created created).re,Grid.gram_pos created_ne,
    fun n s => square s _ (kinetic_vacuum n s)⟩

#print axioms created_trace
#print axioms created_ne
#print axioms kinetic_centered
#print axioms kinetic_variance
end ADM.Split.Peak
