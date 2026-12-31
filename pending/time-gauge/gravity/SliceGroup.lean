import SliceFormBase
import SliceWeakStationary

/-! # Time translation of an attainable energy and a weak velocity -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open MeasureTheory Pair
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {U : ℝ → Op E} {W R Y : Op E} {c δ r t a b : ℝ} {x y : E}

open GroupLaw
variable {Z : ℝ → Op E}
theorem GroupLaw.at_generator (hu : GroupLaw U) (t : ℝ) :
    hu.generator.At U t :=
  fun x => hu.orbit_deriv x t

theorem GroupLaw.orbits (hu : GroupLaw U) (hy : IsSelfAdjoint Y) :
    Orbit U Y (fun s => U (-s) * Y * U s) := by
  refine ⟨hy,hu.inner,fun s => ?_⟩
  rw [← mul_assoc,← mul_assoc,← hu.add,add_neg_cancel,hu.zero,one_mul]

omit [CompleteSpace E] in
theorem GroupLaw.attains_translate (hu : GroupLaw U) {e : ℝ} (h : Attains U t e) (r : ℝ) :
    Attains U r e := by
  obtain ⟨x,w,hx,hw,he⟩ := h
  let d := r - t
  have hr : d+t=r := sub_add_cancel _ _
  have hd : HasDerivAt (fun u => U d (U u x)) (U d w) t :=
    ((U d).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hw
  refine ⟨x,U d w,hx,?_,?_⟩
  · have hn : r-d = t := by dsimp [d]; ring
    rw [← hn] at hd
    have h' := hd.scomp (h:=fun y => y-d) r ((hasDerivAt_id' r).sub_const d)
    simpa only [Function.comp_def,← ContinuousLinearMap.mul_apply,← hu.add,
      add_sub_cancel,add_sub_cancel_left,add_sub_cancel_right,one_smul] using h'
  · rw [← hr,hu.add,ContinuousLinearMap.mul_apply,hu.inner,he]

theorem Orbit.translate (hu : GroupLaw U) (ho : Orbit U Y Z) (d s : ℝ) (x y : E) :
    ⟪x,Z (s+d) y⟫_ℂ = ⟪U d x,Z s (U d y)⟫_ℂ := by
  rw [ho.form,ho.form,hu.add,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply]

theorem Orbit.rate_translate (hu : GroupLaw U) (ho : Orbit U Y Z) (hd : WeakRate Z W t)
    (d : ℝ) :
    WeakRate Z (U (-d) * W * U d) (t + d) := by
  intro x y
  have hh := hd (U d x) (U d y)
  have he : t+d-d=t := by ring
  rw [← he] at hh
  have h := hh.scomp (h:=fun s => s-d) (t+d) ((hasDerivAt_id' (t+d)).sub_const d)
  have htr (s : ℝ) : ⟪U d x,Z (s-d) (U d y)⟫_ℂ = ⟪x,Z s y⟫_ℂ := by
    rw [← ho.translate hu,sub_add_cancel]
  simp only [Function.comp_def,one_smul,htr] at h
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
      ← hu.inner d,← ContinuousLinearMap.mul_apply (U d) (U (-d)),← hu.add,add_neg_cancel,
      hu.zero,ContinuousLinearMap.one_apply]
  exact h
#print axioms GroupLaw.at_generator
#print axioms GroupLaw.orbits
#print axioms GroupLaw.attains_translate
#print axioms Orbit.translate
#print axioms Orbit.rate_translate

end ADM.Slice
