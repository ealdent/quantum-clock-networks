import ConeSector

/-! # Linear combinations of solutions in a fixed selected sector -/
noncomputable section
namespace ADM.Cone.KG
open MeasureTheory Set Filter
open scoped Interval Topology
set_option maxHeartbeats 640000

variable {κ v : ℝ} {U : ℝ × ℝ → ℝ} {f g : Field}

theorem dt_add (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    dt (f+g) = dt f + dt g :=
  funext fun p => ((has_dt hf p.1 p.2).add (has_dt hg p.1 p.2)).deriv

theorem dx_add (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    dx (f+g) = dx f + dx g :=
  funext fun p => ((has_dx hf p.1 p.2).add (has_dx hg p.1 p.2)).deriv

theorem dtt_add (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    dt (dt (f+g)) = dt (dt f) + dt (dt g) := by
  rw [dt_add hf hg]
  exact funext fun p => ((has_dtt hf p.1 p.2).add (has_dtt hg p.1 p.2)).deriv

theorem dxx_add (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    dx (dx (f+g)) = dx (dx f) + dx (dx g) := by
  rw [dx_add hf hg]
  exact funext fun p => ((has_dxx hf p.1 p.2).add (has_dxx hg p.1 p.2)).deriv

theorem dt_smul (c : ℂ) (hf : ContDiff ℝ 2 f) : dt (c • f) = c • dt f :=
  funext fun p => ((has_dt hf p.1 p.2).const_mul c).deriv

theorem dx_smul (c : ℂ) (hf : ContDiff ℝ 2 f) : dx (c • f) = c • dx f :=
  funext fun p => ((has_dx hf p.1 p.2).const_mul c).deriv

theorem dtt_smul (c : ℂ) (hf : ContDiff ℝ 2 f) :
    dt (dt (c • f)) = c • dt (dt f) := by
  rw [dt_smul c hf]
  exact funext fun p => ((has_dtt hf p.1 p.2).const_mul c).deriv

theorem dxx_smul (c : ℂ) (hf : ContDiff ℝ 2 f) :
    dx (dx (c • f)) = c • dx (dx f) := by
  rw [dx_smul c hf]
  exact funext fun p => ((has_dxx hf p.1 p.2).const_mul c).deriv

theorem Solves.zero (v : ℝ) (U : ℝ × ℝ → ℝ) : Solves v U 0 := by
  refine ⟨contDiff_const, fun p => ?_, fun _ => ⟨0, by intros; rfl⟩⟩
  simp [dt, dx]

theorem Solves.add (hf : Solves v U f) (hg : Solves v U g) : Solves v U (f+g) := by
  refine ⟨hf.smooth.add hg.smooth, fun p => ?_, fun T => ?_⟩
  · rw [dtt_add hf.smooth hg.smooth, dxx_add hf.smooth hg.smooth]
    simp only [Pi.add_apply, hf.eqn, hg.eqn]
    ring
  · obtain ⟨A,hA⟩ := hf.support T
    obtain ⟨B,hB⟩ := hg.support T
    refine ⟨max A B, fun t x ht hx => ?_⟩
    rw [Pi.add_apply, hA t x ht (lt_of_le_of_lt (le_max_left _ _) hx),
      hB t x ht (lt_of_le_of_lt (le_max_right _ _) hx), add_zero]

theorem Solves.smul (hf : Solves v U f) (c : ℂ) : Solves v U (c • f) := by
  refine ⟨hf.smooth.const_smul c, fun p => ?_, fun T => ?_⟩
  · rw [dtt_smul c hf.smooth, dxx_smul c hf.smooth]
    simp only [Pi.smul_apply, smul_eq_mul, hf.eqn]
    ring
  · obtain ⟨A,hA⟩ := hf.support T
    exact ⟨A, fun t x ht hx => by rw [Pi.smul_apply, hA t x ht hx, smul_zero]⟩

theorem Initial.add (hi : Initial κ f) (hj : Initial κ g)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) : Initial κ (f+g) := by
  intro x
  rw [dt_add hf hg, Pi.add_apply, hi x, hj x, Pi.add_apply, mul_add]

theorem Initial.smul (hi : Initial κ f) (hf : ContDiff ℝ 2 f) (c : ℂ) :
    Initial κ (c • f) := by
  intro x
  simp only [dt_smul c hf, Pi.smul_apply, smul_eq_mul, hi x]
  ring

/-- The full solution space with the specified derivative condition. -/
def selected (v : ℝ) (U : ℝ × ℝ → ℝ) (κ : ℝ) : Submodule ℂ Field where
  carrier := {f | Solves v U f ∧ Initial κ f}
  zero_mem' := ⟨Solves.zero v U, fun x => by simp [dt]⟩
  add_mem' := fun hf hg => ⟨hf.1.add hg.1, hf.2.add hg.2 hf.1.smooth hg.1.smooth⟩
  smul_mem' := fun c _ hf => ⟨hf.1.smul c, hf.2.smul hf.1.smooth c⟩

theorem selected_iff : f ∈ selected v U κ ↔ Solves v U f ∧ Initial κ f := Iff.rfl

/-- Only uniqueness against the zero solution is needed. -/
def TraceInjective (v : ℝ) (U : ℝ × ℝ → ℝ) (κ : ℝ) : Prop :=
  ∀ f : Field, Solves v U f → Initial κ f → (∀ x : ℝ, f (0,x) = 0) → f = 0

theorem traceInjective_of_zero_data
    (h : ∀ f : Field, Solves v U f → (∀ x : ℝ, f (0,x) = 0) →
      (∀ x : ℝ, dt f (0,x) = 0) → f = 0) : TraceInjective v U κ := by
  intro f hf hi h0
  exact h f hf h0 fun x => by rw [hi x, h0 x, mul_zero]

#print axioms Solves.zero
#print axioms Solves.add
#print axioms Solves.smul
#print axioms Initial.add
#print axioms Initial.smul
#print axioms selected
#print axioms traceInjective_of_zero_data
end ADM.Cone.KG
