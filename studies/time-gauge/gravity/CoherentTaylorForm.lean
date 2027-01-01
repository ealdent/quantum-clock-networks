import CoherentTaylorJet

/-! # Coherent kernels recover exactly the coefficients on their finite support -/
noncomputable section
namespace ADM.Quantum.Bargmann
open scoped ContDiff ComplexConjugate

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem jet_zero_fn (w : List (Label ι)) : jet w (fun _ => 0) = fun _ => 0 := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    funext x
    simp [ih, D]

theorem jet_finset_sum {α : Type} (w : List (Label ι)) {x : Phase ι}
    (S : Finset α) (F : α → Phase ι → ℂ) (h : ∀ i ∈ S, ContDiffAt ℝ w.length (F i) x) :
    jet w (fun y => ∑ i ∈ S, F i y) x = ∑ i ∈ S, jet w (F i) x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [jet_zero_fn]
  | @insert i S hi ih =>
    have hs : ∀ j ∈ S, ContDiffAt ℝ w.length (F j) x :=
      fun j hj => h j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    rw [jet_add_fin w (h i (Finset.mem_insert_self _ _)) (ContDiffAt.sum hs), ih hs]

theorem weight_pair_ne_zero (μ ν : Multiset ι) :
    (weight μ : ℂ) * (weight ν : ℂ) ≠ 0 := by
  exact_mod_cast (mul_pos (weight_pos μ) (weight_pos ν)).ne'

theorem jet_coherentTerm (w : List (Label ι)) (s : ℝ) (μ ν : Multiset ι) (a : ℂ) :
    jet w (fun x => conj (coherentCoeff μ x.2) * a * coherentCoeff ν x.2) (origin s) =
      if μ = wordOcc true w ∧ ν = wordOcc false w then
        a * ((weight μ : ℂ) * (weight ν : ℂ)) else 0 := by
  have he : (fun x : Phase ι => conj (coherentCoeff μ x.2) * a * coherentCoeff ν x.2) =
      fun x => a / ((weight μ : ℂ) * (weight ν : ℂ)) * monoPair μ ν x := by
    funext x
    simp only [coherentCoeff, map_div₀, Complex.conj_ofReal, monoPair]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [he, jet_const_mul w _ (monoPair_smooth μ ν).contDiffAt, jet_monoPair]
  split
  · rw [← mul_pow, sq, ← mul_assoc, div_mul_cancel₀ _ (weight_pair_ne_zero μ ν)]
  · rw [mul_zero]

/-- Exact coefficient extraction, including the value zero off the retained block. -/
theorem jet_coherentForm (E : Finset (Multiset ι)) (A : Multiset ι → Multiset ι → ℂ)
    (w : List (Label ι)) (s : ℝ) :
    jet w (coherentForm E A) (origin s) =
      if wordOcc true w ∈ E ∧ wordOcc false w ∈ E then
        A (wordOcc true w) (wordOcc false w) *
          ((weight (wordOcc true w) : ℂ) * (weight (wordOcc false w) : ℂ)) else 0 := by
  let F := fun (μ ν : Multiset ι) (x : Phase ι) =>
    conj (coherentCoeff μ x.2) * A μ ν * coherentCoeff ν x.2
  have h (μ ν : Multiset ι) : ContDiffAt ℝ w.length (F μ ν) (origin s) :=
    contDiffAt_infty.mp (coherentTerm_smooth μ ν (A μ ν)).contDiffAt _
  change jet w (fun x => ∑ μ ∈ E, ∑ ν ∈ E, F μ ν x) (origin s) = _
  rw [jet_finset_sum w E (fun μ x => ∑ ν ∈ E, F μ ν x)
    (fun μ _ => ContDiffAt.sum fun ν _ => h μ ν)]
  have hrow (μ : Multiset ι) := jet_finset_sum w E (F μ) (fun ν _ => h μ ν)
  simp_rw [hrow]
  unfold F
  simp_rw [jet_coherentTerm, ite_and]
  simp [Finset.sum_ite_irrel]

theorem entry_coherentForm (E : Finset (Multiset ι)) (A : Multiset ι → Multiset ι → ℂ)
    (s : ℝ) (μ ν : Multiset ι) :
    entry (coherentForm E A) s μ ν = if μ ∈ E ∧ ν ∈ E then A μ ν else 0 := by
  rw [entry, jet_coherentForm]
  simp only [wordOcc_labels, ↓reduceIte, Bool.false_eq_true]
  split
  · exact mul_div_cancel_right₀ _ (weight_pair_ne_zero μ ν)
  · exact zero_div _

#print axioms jet_finset_sum
#print axioms jet_coherentTerm
#print axioms jet_coherentForm
#print axioms entry_coherentForm
end ADM.Quantum.Bargmann
