import BargmannMatrix
import BargmannAlgebra

/-! # Coherent monomials and their real directional derivatives -/
noncomputable section
namespace ADM.Quantum.Bargmann
open scoped ContDiff ComplexConjugate

variable {ι : Type}

def mono (μ : Multiset ι) (z : ι → ℂ) : ℂ := (μ.map z).prod

@[simp] theorem mono_zero (z : ι → ℂ) : mono 0 z = 1 := by simp [mono]

@[simp] theorem mono_cons (i : ι) (μ : Multiset ι) (z : ι → ℂ) :
    mono (i ::ₘ μ) z = z i * mono μ z := by simp [mono]

theorem mono_at_zero [DecidableEq ι] (μ : Multiset ι) :
    mono μ 0 = if μ = 0 then 1 else 0 := by
  induction μ using Multiset.induction_on with
  | empty => simp
  | cons i μ _ => simp

variable [Fintype ι]

private def phaseCoord (i : ι) : Phase ι →L[ℝ] ℂ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℂ) i).comp
    (ContinuousLinearMap.snd ℝ ℝ (ι → ℂ))

theorem mono_smooth (μ : Multiset ι) : ContDiff ℝ ∞ (fun x : Phase ι => mono μ x.2) := by
  induction μ using Multiset.induction_on with
  | empty =>
    simp only [mono_zero]
    exact contDiff_const
  | cons i μ ih =>
    simp only [mono_cons]
    exact (phaseCoord i).contDiff.mul ih

theorem conj_mono_smooth (μ : Multiset ι) :
    ContDiff ℝ ∞ (fun x : Phase ι => conj (mono μ x.2)) :=
  Complex.conjCLE.toContinuousLinearMap.contDiff.comp (mono_smooth μ)

variable [DecidableEq ι]

/-- Coefficient of the occupation basis vector in the unnormalised coherent state. -/
def coherentCoeff (μ : Multiset ι) (z : ι → ℂ) : ℂ := mono μ z / (weight μ : ℂ)

/-- The finite diagonal coherent kernel of the matrix restricted to `E × E`. -/
def coherentForm (E : Finset (Multiset ι)) (A : Multiset ι → Multiset ι → ℂ)
    (x : Phase ι) : ℂ :=
  ∑ μ ∈ E, ∑ ν ∈ E, conj (coherentCoeff μ x.2) * A μ ν * coherentCoeff ν x.2

theorem coherentCoeff_smooth (μ : Multiset ι) :
    ContDiff ℝ ∞ (fun x : Phase ι => coherentCoeff μ x.2) :=
  (mono_smooth μ).div_const _

theorem coherentTerm_smooth (μ ν : Multiset ι) (a : ℂ) :
    ContDiff ℝ ∞ (fun x : Phase ι =>
      conj (coherentCoeff μ x.2) * a * coherentCoeff ν x.2) :=
  ((Complex.conjCLE.toContinuousLinearMap.contDiff.comp (coherentCoeff_smooth μ)).mul
    contDiff_const).mul (coherentCoeff_smooth ν)

theorem coherentForm_smooth (E : Finset (Multiset ι)) (A : Multiset ι → Multiset ι → ℂ) :
    ContDiff ℝ ∞ (coherentForm E A) := by
  unfold coherentForm
  exact ContDiff.sum fun μ _ => ContDiff.sum fun ν _ => coherentTerm_smooth μ ν (A μ ν)

/-- Each occurrence contributes the same monomial with one factor removed. -/
theorem fderiv_mono_dir (μ : Multiset ι) (x : Phase ι) (i : ι) (a : ℂ) :
    fderiv ℝ (fun y : Phase ι => mono μ y.2) x (0, Pi.single i a) =
      (μ.count i : ℂ) * (mono (μ.erase i) x.2 * a) := by
  have h := HasFDerivAt.multiset_prod (𝕜 := ℝ) (u := μ) (x := x)
    (g := fun (j : ι) (y : Phase ι) => y.2 j) (g' := phaseCoord)
    (fun j _ => (phaseCoord j).hasFDerivAt)
  unfold mono
  rw [h.fderiv, Finset.sum_multiset_map_count, ContinuousLinearMap.sum_apply,
    Finset.sum_eq_single i]
  · simp [ContinuousLinearMap.smul_apply, phaseCoord, nsmul_eq_mul]
  · intro j _ hji
    simp [ContinuousLinearMap.smul_apply, phaseCoord, hji]
  · intro hi
    have hzero := Multiset.count_eq_zero_of_notMem (show i ∉ μ by simpa using hi)
    simp [hzero]

theorem D_mono (i : ι) (b : Bool) (μ : Multiset ι) (x : Phase ι) :
    D (i,b) (fun y : Phase ι => mono μ y.2) x =
      if b then 0 else (μ.count i : ℂ) * mono (μ.erase i) x.2 := by
  have hi (z : ℂ) : Complex.I * (z * Complex.I) = -z := by
    rw [mul_left_comm, Complex.I_mul_I, mul_neg_one]
  simp only [D, fderiv_mono_dir, mul_one, ← mul_assoc (μ.count i : ℂ) _ Complex.I]
  cases b <;> simp [hi]

/-- A mixed monomial with outgoing occupation first. -/
def monoPair (μ ν : Multiset ι) (x : Phase ι) : ℂ :=
  conj (mono μ x.2) * mono ν x.2

omit [DecidableEq ι] in
theorem monoPair_smooth (μ ν : Multiset ι) : ContDiff ℝ ∞ (monoPair μ ν) :=
  (conj_mono_smooth μ).mul (mono_smooth ν)

private theorem D_product_at (l : Label ι) {x : Phase ι} {f g : Phase ι → ℂ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    D l (fun y => f y * g y) x = D l f x * g x + f x * D l g x := by
  rw [D, fderiv_fun_mul hf hg]
  simp only [D, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

/-- A Wirtinger derivative removes one occurrence on exactly the selected side. -/
theorem D_monoPair (i : ι) (b : Bool) (μ ν : Multiset ι) :
    D (i,b) (monoPair μ ν) =
      if b then (fun y => (μ.count i : ℂ) * monoPair (μ.erase i) ν y)
      else (fun y => (ν.count i : ℂ) * monoPair μ (ν.erase i) y) := by
  funext x
  unfold monoPair
  rw [D_product_at _ ((conj_mono_smooth μ).differentiable (by simp) x)
    ((mono_smooth ν).differentiable (by simp) x),
    D_conj _ ((mono_smooth μ).differentiable (by simp) x)]
  cases b <;> simp [flip, D_mono] <;> ring

#print axioms coherentForm_smooth
#print axioms fderiv_mono_dir
#print axioms D_mono
#print axioms D_monoPair
end ADM.Quantum.Bargmann
