import CoherentTaylorForm

/-! # Wirtinger Euler operators count occurrences in an arbitrary jet -/
noncomputable section
namespace ADM.Quantum.Bargmann
open scoped ContDiff ComplexConjugate

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {f g : Phase ι → ℂ} {x : Phase ι}

/-- The coordinate differentiated by a label, with the same conjugation convention as `D`. -/
def jetCoord (a : Label ι) (x : Phase ι) : ℂ :=
  if a.2 then conj (x.2 a.1) else x.2 a.1

omit [DecidableEq ι] in
theorem jetCoord_smooth (a : Label ι) : ContDiff ℝ ∞ (jetCoord a) := by
  rcases a with ⟨i,b⟩
  cases b
  · simpa [jetCoord,mono] using mono_smooth ({i} : Multiset ι)
  · simpa [jetCoord,mono] using conj_mono_smooth ({i} : Multiset ι)

private theorem D_plain (l : Label ι) (j : ι) (x : Phase ι) :
    D l (fun y => y.2 j) x = if l = (j,false) then 1 else 0 := by
  rcases l with ⟨i,b⟩
  by_cases h : i = j
  · subst j
    cases b <;> simpa [mono] using D_mono i _ ({i} : Multiset ι) x
  · cases b <;> simpa [mono,h,Ne.symm h] using D_mono i _ ({j} : Multiset ι) x

theorem D_jetCoord (l a : Label ι) (x : Phase ι) :
    D l (jetCoord a) x = if l = a then 1 else 0 := by
  rcases a with ⟨j,b⟩
  cases b
  · exact D_plain l j x
  · have hd : DifferentiableAt ℝ (fun y : Phase ι => y.2 j) x :=
      (jetCoord_smooth (j,false)).differentiable (by simp) x
    change D l (fun y => conj (y.2 j)) x = _
    rw [D_conj l hd, D_plain]
    rcases l with ⟨i,c⟩
    cases c <;> simp [flip,apply_ite]

theorem D_product (l : Label ι) (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    D l (fun y => f y * g y) x = D l f x * g x + f x * D l g x := by
  rw [D, fderiv_fun_mul hf hg]
  simp only [D, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

theorem D_contDiff (l : Label ι) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (D l f) :=
  contDiff_iff_contDiffAt.mpr fun _ => D_smooth l hf.contDiffAt

def euler (a : Label ι) (f : Phase ι → ℂ) (x : Phase ι) : ℂ :=
  jetCoord a x * D a f x

theorem euler_smooth (a : Label ι) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (euler a f) :=
  (jetCoord_smooth a).mul (D_contDiff a hf)

/-- Commuting a derivative through the Euler operator produces one copy
of the derivative precisely when the labels match. -/
theorem D_euler (l a : Label ι) (hf : ContDiff ℝ ∞ f) :
    D l (euler a f) =
      fun y => (if l = a then (1:ℂ) else 0) * D l f y + euler a (D l f) y := by
  funext y
  unfold euler
  rw [D_product _ ((jetCoord_smooth a).differentiable (by simp) y)
    ((D_contDiff a hf).differentiable (by simp) y), D_jetCoord,
    D_comm l a (by simpa using contDiffAt_infty.mp (hf.contDiffAt (x := y)) 2)]
  split
  · subst l
    rfl
  · simp

theorem jet_euler (a : Label ι) (w : List (Label ι)) (s : ℝ) (hf : ContDiff ℝ ∞ f) :
    jet w (euler a f) (origin s) =
      ((wordOcc a.2 w).count a.1 : ℂ) * jet w f (origin s) := by
  induction w using List.reverseRecOn generalizing f with
  | nil => simp [euler,jetCoord,origin]
  | append_singleton w l ih =>
    have hd := D_contDiff l hf
    rw [jet_append, jet_append, jet_cons, jet_cons, jet_nil, jet_nil, D_euler l a hf,
      jet_add w (contDiffAt_const.mul hd.contDiffAt) (euler_smooth a hd).contDiffAt,
      jet_const_mul w _ hd.contDiffAt, ih hd]
    rcases l with ⟨i,b⟩
    rcases a with ⟨j,c⟩
    by_cases hc : b = c <;> by_cases hi : i = j <;>
      simp [wordOcc_snoc,hc,hi,Ne.symm]
    ring

#print axioms D_jetCoord
#print axioms D_euler
#print axioms jet_euler
end ADM.Quantum.Bargmann
