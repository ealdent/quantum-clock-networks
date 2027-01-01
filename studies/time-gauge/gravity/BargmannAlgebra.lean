import BargmannPerm

/-! # Complex linearity and conjugation of the coefficients -/
noncomputable section
namespace ADM.Quantum.Bargmann
open Filter Set
open scoped Topology ContDiff ComplexConjugate
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 120000

variable {ι : Type}

variable [Fintype ι] [DecidableEq ι]
variable {x : Phase ι} {f g : Phase ι → ℂ}

theorem jet_perm_germ {w v : List (Label ι)} (hp : w.Perm v)
    (h : ContDiffAt ℝ w.length f x) : jet w f =ᶠ[𝓝 x] jet v f := by
  filter_upwards [h.eventually (by simp)] with y hy
  exact jet_perm_fin hp hy

theorem D_add (l : Label ι) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    D l (fun y => f y + g y) x = D l f x + D l g x := by
  change D l (f+g) x = _
  rw [D,fderiv_add hf hg]
  simp only [D,ContinuousLinearMap.add_apply]
  ring

theorem D_const_mul (l : Label ι) (b : ℂ) (hf : DifferentiableAt ℝ f x) :
    D l (fun y => b * f y) x = b * D l f x := by
  rw [D,fderiv_const_mul hf]
  simp only [D,ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

theorem D_conj (l : Label ι) (hf : DifferentiableAt ℝ f x) :
    D l (fun y => conj (f y)) x = conj (D (flip l) f x) := by
  have he := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x hf.hasFDerivAt
  change D l (Complex.conjCLE.toContinuousLinearMap ∘ f) x = _
  rw [D,he.fderiv]
  rcases l with ⟨i,b⟩
  cases b <;> simp [flip,D,ContinuousLinearMap.comp_apply,Complex.conjCLE_apply,map_ofNat]

theorem jet_add_fin (w : List (Label ι)) (hf : ContDiffAt ℝ w.length f x)
    (hg : ContDiffAt ℝ w.length g x) :
    jet w (fun y => f y + g y) x = jet w f x + jet w g x := by
  induction w generalizing x with
  | nil => rfl
  | cons l w ih =>
    have he : jet w (fun y => f y + g y) =ᶠ[𝓝 x] (fun y => jet w f y + jet w g y) := by
      filter_upwards [hf.eventually (by simp),hg.eventually (by simp)] with y h k
      exact ih (h.of_le (Nat.cast_le.mpr (by simp))) (k.of_le (Nat.cast_le.mpr (by simp)))
    exact ((D_congr l he).eq_of_nhds).trans (D_add l (jet_deriv w hf) (jet_deriv w hg))

theorem jet_const_mul_fin (w : List (Label ι)) (b : ℂ) (hf : ContDiffAt ℝ w.length f x) :
    jet w (fun y => b * f y) x = b * jet w f x := by
  induction w generalizing x with
  | nil => rfl
  | cons l w ih =>
    have he : jet w (fun y => b * f y) =ᶠ[𝓝 x] (fun y => b * jet w f y) := by
      filter_upwards [hf.eventually (by simp)] with y hy
      exact ih (hy.of_le (Nat.cast_le.mpr (by simp)))
    exact ((D_congr l he).eq_of_nhds).trans (D_const_mul l b (jet_deriv w hf))

theorem jet_conj_fin (w : List (Label ι)) (hf : ContDiffAt ℝ w.length f x) :
    jet w (fun y => conj (f y)) x = conj (jet (w.map flip) f x) := by
  induction w generalizing x with
  | nil => rfl
  | cons l w ih =>
    have he : jet w (fun y => conj (f y)) =ᶠ[𝓝 x] (fun y => conj (jet (w.map flip) f y)) := by
      filter_upwards [hf.eventually (by simp)] with y hy
      exact ih (hy.of_le (Nat.cast_le.mpr (by simp)))
    have hh : DifferentiableAt ℝ (jet (w.map flip) f) x :=
      jet_deriv _ (by rw [List.length_map]; exact hf)
    exact ((D_congr l he).eq_of_nhds).trans (D_conj l hh)

theorem jet_add (w : List (Label ι)) (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    jet w (fun y => f y + g y) x = jet w f x + jet w g x :=
  jet_add_fin w (contDiffAt_infty.mp hf _) (contDiffAt_infty.mp hg _)

theorem jet_const_mul (w : List (Label ι)) (b : ℂ) (hf : ContDiffAt ℝ ∞ f x) :
    jet w (fun y => b * f y) x = b * jet w f x :=
  jet_const_mul_fin w b (contDiffAt_infty.mp hf _)

theorem jet_conj (w : List (Label ι)) (hf : ContDiffAt ℝ ∞ f x) :
    jet w (fun y => conj (f y)) x = conj (jet (w.map flip) f x) :=
  jet_conj_fin w (contDiffAt_infty.mp hf _)

theorem jet_real (w : List (Label ι)) (hf : ContDiffAt ℝ ∞ f x)
    (hr : (fun y => conj (f y)) =ᶠ[𝓝 x] f) :
    conj (jet w f x) = jet (w.map flip) f x := by
  have hh := (jet_conj w hf).symm.trans (jet_congr_at w hr)
  exact (congrArg (starRingEnd ℂ) hh.symm).trans (starRingEnd_self_apply _)

#print axioms D_conj
#print axioms jet_add
#print axioms jet_const_mul
#print axioms jet_conj
#print axioms jet_real
end ADM.Quantum.Bargmann
