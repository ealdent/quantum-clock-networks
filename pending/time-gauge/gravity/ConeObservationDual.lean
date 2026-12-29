import ConeUnique

/-! # Cauchy data on an arbitrary terminal slice -/
noncomputable section
namespace ADM.Cone.KG.Observe
open MeasureTheory Set Filter
open scoped Interval Topology RealInnerProductSpace ContDiff
set_option maxHeartbeats 850000

def shift (t : ℝ) (f : Field) (p : ℝ × ℝ) := f (p.1+t,p.2)

def potential (t : ℝ) (U : ℝ × ℝ → ℝ) (p : ℝ × ℝ) := U (p.1+t,p.2)

variable {v : ℝ} {U : ℝ × ℝ → ℝ} {f : Field}

theorem dt_shift (t : ℝ) (hf : Differentiable ℝ f) : dt (shift t f) = shift t (dt f) := by
  funext p
  have hd : Differentiable ℝ (fun s => f (s,p.2)) :=
    hf.comp (differentiable_id.prodMk (differentiable_const _))
  have h := ((hd (p.1+t)).hasDerivAt).scomp p.1 ((hasDerivAt_id' p.1).add_const t)
  rw [one_smul] at h
  exact h.deriv

theorem dx_shift (t : ℝ) (f : Field) : dx (shift t f) = shift t (dx f) := rfl

theorem solves_shift (t : ℝ) (hf : Solves v U f) :
    Solves v (potential t U) (shift t f) := by
  refine ⟨hf.smooth.comp (f := fun p : ℝ × ℝ => (p.1+t,p.2)) (by fun_prop), ?_, ?_⟩
  · intro p
    rw [dt_shift t (hf.smooth.differentiable (by norm_num)),
      dt_shift t ((dt_smooth hf.smooth).differentiable le_rfl), dx_shift, dx_shift]
    exact hf.eqn (p.1+t,p.2)
  · intro T
    obtain ⟨R,hR⟩ := hf.support (T+|t|)
    exact ⟨R, fun s x hs hx => hR (s+t) x ((abs_add_le s t).trans (add_le_add_right hs _)) hx⟩

theorem terminal (hv : v ≠ 0) (hu : ContDiff ℝ 1 U) (t : ℝ) {a : ℝ → ℂ}
    (ha : ContDiff ℝ 1 a) (hs : HasCompactSupport a) :
    ∃ g : Field, Solves v U g ∧ (∀ x : ℝ, g (t,x) = 0) ∧ (∀ x : ℝ, dt g (t,x) = a x) := by
  have hU : ContDiff ℝ 1 (potential t U) :=
    hu.comp (f := fun p : ℝ × ℝ => (p.1+t,p.2)) (by fun_prop)
  have hz : ContDiff ℝ 2 (fun _ : ℝ => (0:ℂ)) := contDiff_const
  have hg := evolution_solves hv hU hz ha HasCompactSupport.zero hs
  have h := solves_shift (-t) hg
  have e : potential (-t) (potential t U) = U := by ext p; simp [potential]
  rw [e] at h
  refine ⟨_, h, fun x => ?_, fun x => ?_⟩
  · simp only [shift, add_neg_cancel]
    exact evolution_trace v hU hz ha x
  · rw [dt_shift _ (hg.smooth.differentiable (by norm_num))]
    simp only [shift, add_neg_cancel]
    exact evolution_velocity hv hU hz ha x

theorem dual_solution (hv : v ≠ 0) (hu : ContDiff ℝ 1 U) (hf : Solves v U f) (t : ℝ) :
    ∃ g : Field, Solves v U g ∧ (∀ x : ℝ, g (t,x) = 0) ∧
      (∀ x : ℝ, dt g (t,x) = f (t,x)) := by
  have h : ContDiff ℝ 2 (fun x : ℝ => f (t,x)) :=
    hf.smooth.comp (f := fun x => (t,x)) (contDiff_const.prodMk contDiff_id)
  exact terminal hv hu t (h.of_le (by norm_num)) (hf.support.compact t)

#print axioms dt_shift
#print axioms dx_shift
#print axioms solves_shift
#print axioms terminal
#print axioms dual_solution
end ADM.Cone.KG.Observe
