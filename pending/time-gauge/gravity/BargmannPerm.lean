import BargmannSmooth

/-! # Symmetry of the Wirtinger derivatives of a finite jet -/
noncomputable section
namespace ADM.Quantum.Bargmann
open Filter Set
open scoped Topology ContDiff ComplexConjugate
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 120000

variable {ι : Type}

variable [Fintype ι] [DecidableEq ι]
variable {x : Phase ι} {f g : Phase ι → ℂ}

def probe (l : Label ι) : (Phase ι →L[ℝ] ℂ) →L[ℝ] ℂ :=
  (2:ℂ)⁻¹ • (ContinuousLinearMap.apply ℝ ℂ (0,Pi.single l.1 1) +
    (if l.2 then Complex.I else -Complex.I) •
      ContinuousLinearMap.apply ℝ ℂ (0,Pi.single l.1 Complex.I))

theorem D_probe (l : Label ι) (f : Phase ι → ℂ) :
    D l f = probe l ∘ fderiv ℝ f := by
  funext y
  simp only [D,Function.comp_apply,probe,ContinuousLinearMap.smul_apply,smul_eq_mul,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.apply_apply,div_eq_mul_inv]
  rw [mul_comm]

theorem fderiv_D (l : Label ι) (h : ContDiffAt ℝ 2 f x) (v : Phase ι) :
    fderiv ℝ (D l f) x v =
    (fderiv ℝ (fderiv ℝ f) x v (0,Pi.single l.1 1) +
      (if l.2 then Complex.I else -Complex.I) *
      fderiv ℝ (fderiv ℝ f) x v (0,Pi.single l.1 Complex.I)) / 2 := by
  have h₁ : ContDiffAt ℝ 1 (fderiv ℝ f) x := h.fderiv_right (by norm_num)
  have hh := (probe l).hasFDerivAt.comp x (h₁.differentiableAt le_rfl).hasFDerivAt
  rw [D_probe,hh.fderiv,ContinuousLinearMap.comp_apply]
  simp only [probe,ContinuousLinearMap.smul_apply,smul_eq_mul,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.apply_apply,div_eq_mul_inv]
  rw [mul_comm]

theorem D_comm (a b : Label ι) (h : ContDiffAt ℝ 2 f x) :
    D a (D b f) x = D b (D a f) x := by
  have hs := h.isSymmSndFDerivAt (by simp)
  conv_lhs => rw [D]
  conv_rhs => rw [D]
  rw [fderiv_D b h,fderiv_D b h,fderiv_D a h,fderiv_D a h]
  rw [hs (0,Pi.single a.1 1) (0,Pi.single b.1 1),
    hs (0,Pi.single a.1 1) (0,Pi.single b.1 Complex.I),
    hs (0,Pi.single a.1 Complex.I) (0,Pi.single b.1 1),
    hs (0,Pi.single a.1 Complex.I) (0,Pi.single b.1 Complex.I)]
  ring

theorem jet_perm_fin {w v : List (Label ι)} (hp : w.Perm v)
    (h : ContDiffAt ℝ w.length f x) : jet w f x = jet v f x := by
  induction hp generalizing x with
  | nil => rfl
  | @cons a w v _ ih =>
    apply (D_congr a (f := jet w f) (g := jet v f) (x := x) _).eq_of_nhds
    have h' : ContDiffAt ℝ w.length f x :=
      h.of_le (Nat.cast_le.mpr (by simp))
    filter_upwards [h'.eventually (by simp)] with y hy
    exact ih hy
  | swap a b w =>
    have hh : ContDiffAt ℝ 2 (jet w f) x := by
      simpa using jet_regular w 2 h
    exact D_comm b a hh
  | @trans w v r hp _ ih jh =>
    exact (ih h).trans (jh (by rwa [← hp.length_eq]))

theorem jet_perm {w v : List (Label ι)} (hp : w.Perm v) (h : ContDiffAt ℝ ∞ f x) :
    jet w f x = jet v f x := jet_perm_fin hp (contDiffAt_infty.mp h _)

#print axioms D_comm
#print axioms jet_perm_fin
#print axioms jet_perm
end ADM.Quantum.Bargmann
