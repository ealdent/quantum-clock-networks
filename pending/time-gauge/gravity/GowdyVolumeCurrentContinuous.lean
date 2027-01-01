import GowdyVolumeCurrentRate

/-! # Jointly continuous flux and the cost of a band -/
noncomputable section
namespace ADM.Gowdy.VolumeCurrent
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory Set VolumeFlow VolumeProp VolumeTrace
open ArealFourier (fourier)
open scoped InnerProductSpace ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {x z w : Kin E} {R c : ℝ} {P C : E →L[ℂ] E}

omit [CompleteSpace E] in
theorem multiply (hR : 0 ≤ R) (hx : Band R x) :
    ∃ w : Kin E, TimesK x w ∧ Band R w ∧ ‖w‖ ≤ R * ‖x‖ := by
  let g := fun k : ℝ => (k:ℂ) • x k
  have hb : ∀ᵐ k : ℝ, ‖g k‖ ≤ R * ‖x k‖ := by
    filter_upwards [hx] with k hk
    rw [show g k = (k:ℂ) • x k from rfl,norm_smul,Complex.norm_real,Real.norm_eq_abs]
    by_cases h : k ∈ Icc (-R) R
    · exact mul_le_mul_of_nonneg_right (abs_le.mpr h) (norm_nonneg _)
    rw [hk h,norm_zero,mul_zero,mul_zero]
  have hg : MemLp g 2 (volume : Measure ℝ) :=
    (Lp.memLp x).of_le_mul (c := R)
      (Complex.continuous_ofReal.measurable.aestronglyMeasurable.smul (Lp.memLp x).1) hb
  refine ⟨hg.toLp g,hg.coeFn_toLp.symm,?_,?_⟩
  · filter_upwards [hg.coeFn_toLp,hx] with k hk hxk hs
    rw [hk,show g k = (k:ℂ) • x k from rfl,hxk hs,smul_zero]
  · have ht : ‖hg.toLp g‖ ≤ ‖(R:ℂ) • x‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [hg.coeFn_toLp,Lp.coeFn_smul (R:ℂ) x,hb] with k hk ht hh
      rw [hk,ht,Pi.smul_apply,norm_smul (R:ℂ),Complex.norm_real (r := R),Real.norm_eq_abs R,abs_of_nonneg hR]
      exact hh
    rwa [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hR] at ht

theorem current_nonneg (hC : ∀ y, 0 ≤ (⟪y,C y⟫_ℂ).re)
    (R c : ℝ) (x z : Kin E) : 0 ≤ current C R c x z :=
  add_nonneg (by positivity) (hC _)

variable (A : Model E)

def flux (R : ℝ) (x z : Kin E) (a b c : ℝ) :=
  current (A.C b) R c ((history A).U a b x) ((history A).U a b z)

theorem flux_nonneg (R : ℝ) (x z : Kin E) (a b c : ℝ) :
    0 ≤ flux A R x z a b c := current_nonneg (A.C_pos b) _ _ _ _

theorem trace_joint (R : ℝ) (a : ℝ) (x : Kin E) :
    Continuous (fun p : ℝ × ℝ => T R p.2 ((history A).U a p.1 x)) := by
  have hu : Continuous (fun p : ℝ × ℝ => (history A).U a p.1 x) := by
    have h := (history A).joint.comp (show Continuous
      (fun p : ℝ × ℝ => (a,p.1,x)) from continuous_const.prodMk (continuous_fst.prodMk continuous_const))
    exact h
  have h := (T_joint R (E := E)).comp (continuous_snd.prodMk hu)
  exact h

theorem flux_joint (R : ℝ) (x z : Kin E) (a : ℝ) :
    Continuous (fun p : ℝ × ℝ => flux A R x z a p.1 p.2) := by
  have hx := trace_joint A R a x
  have hz := trace_joint A R a z
  have ht := (A.C_cont.comp (continuous_fst (Y := ℝ))).clm_apply hz
  exact (continuous_const.mul (hx.norm.pow 2)).add (Complex.continuous_re.comp (hz.inner ht))

theorem flux_continuous (R : ℝ) (x z : Kin E) (a c : ℝ) :
    Continuous (fun t => flux A R x z a t c) := by
  have h := (flux_joint A R x z a).comp (continuous_id.prodMk (continuous_const (y := c)))
  exact h

#print axioms multiply
#print axioms current_nonneg
#print axioms flux
#print axioms flux_nonneg
#print axioms trace_joint
#print axioms flux_joint
#print axioms flux_continuous

end ADM.Gowdy.VolumeCurrent
