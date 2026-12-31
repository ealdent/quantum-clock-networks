import SliceCommonNullBase

/-! A countable family of evaluations detects equality of two encoded families. -/

noncomputable section
namespace ADM.Slice.Direct
open MeasureTheory TopologicalSpace Set

/-- The tests depend only on the two families. They work simultaneously for
every pair of parameters, without any measurability condition. -/
theorem Encoded.detect {z w : ℝ → Surface → ℂ} (hz : Encoded z) (hw : Encoded w) :
    ∃ T : Set Surface, T.Countable ∧
      ∀ r s, (∀ A ∈ T, z r A = w s A) → z r = w s := by
  obtain ⟨P,_,_,p,g,hg,ez⟩ := hz
  obtain ⟨Q,_,_,q,f,hf,ew⟩ := hw
  let V (A : Surface) := {u : P × Q | g A u.1 ≠ f A u.2}
  have ho : ∀ A, IsOpen (V A) := fun A =>
    isOpen_ne_fun ((hg A).comp continuous_fst) ((hf A).comp continuous_snd)
  obtain ⟨T,hT,hcover⟩ := isOpen_iUnion_countable V ho
  refine ⟨T,hT,fun r s he => funext fun A => ?_⟩
  by_contra hne
  have hu : (p r,q s) ∈ ⋃ B, V B :=
    mem_iUnion.mpr ⟨A,by rw [ez,ew] at hne; exact hne⟩
  rw [← hcover] at hu
  obtain ⟨B,hB,hneq⟩ := mem_iUnion₂.mp hu
  exact hneq ((ez r B).symm.trans ((he B hB).trans (ew s B)))

/-- Countably many almost-everywhere equalities suffice for a common null set. -/
theorem Encoded.common {z w : ℝ → Surface → ℂ} (hz : Encoded z) (hw : Encoded w)
    {μ : Measure ℝ} (h : ∀ A, ∀ᵐ r ∂μ, z r A = w r A) :
    ∀ᵐ r ∂μ, z r = w r := by
  obtain ⟨T,hT,hd⟩ := hz.detect hw
  have h' : ∀ᵐ r ∂μ, ∀ A ∈ T, z r A = w r A :=
    (ae_ball_iff hT).mpr (fun A _ => h A)
  filter_upwards [h'] with r hr using hd r r hr

theorem lift_eq_iff (z w : ↥raw) :
    lift z = lift w ↔ ∀ᵐ r ∂(volume : Measure ℝ), z.val r = w.val r := by
  constructor
  · intro he
    apply (mem_raw.mp z.property).1.common (mem_raw.mp w.property).1
    intro A
    have hz := lift_ae z A
    rw [he] at hz
    exact hz.symm.trans (lift_ae w A)
  · intro he
    refine funext fun A => Lp.ext ?_
    filter_upwards [lift_ae z A,lift_ae w A,he] with r hz hw hr
    exact hz.trans ((congrFun hr A).trans hw.symm)

/-- A bounded continuous family times a common L² wave admits a single
encoding, even though the bounds can depend on the surface. -/
theorem pure_mem (F : ℝ → Surface → ℂ) (hc : ∀ A, Continuous (fun r => F r A))
    (hb : ∀ A, ∃ C : ℝ, ∀ r, ‖F r A‖ ≤ C) (ψ : Shift.H) :
    (fun r A => F r A * ψ r) ∈ raw := by
  refine mem_raw.mpr ⟨?_,?_⟩
  · exact ⟨ℝ × ℂ,inferInstance,inferInstance,fun r => (r,ψ r),
      fun A u => F u.1 A * u.2,
      fun A => ((hc A).comp continuous_fst).mul continuous_snd,fun _ _ => rfl⟩
  · intro A
    obtain ⟨C,hC⟩ := hb A
    apply (Lp.memLp ψ).of_le_mul (c := C)
      ((hc A).aestronglyMeasurable.mul (Lp.aestronglyMeasurable ψ))
    filter_upwards with r
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul_of_nonneg_right (hC r) (norm_nonneg _)

#print axioms Encoded.detect
#print axioms Encoded.common
#print axioms lift_eq_iff
#print axioms pure_mem

end ADM.Slice.Direct
