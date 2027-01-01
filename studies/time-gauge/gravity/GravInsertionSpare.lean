import HalfMomentsPositive

/-! # A new Gaussian coordinate independent of any finite list of cylinders -/
noncomputable section
namespace ADM.Quantum.HalfFock.Insertion
open TorusSpace Polynomial Variance Moments
open scoped ComplexConjugate Topology InnerProductSpace
set_option maxHeartbeats 1280000
set_option synthInstance.maxHeartbeats 248000
set_option synthInstance.maxSize 2380

def pairing (f : R) : R →ₗ[ℝ] ℝ := avg.comp (LinearMap.mul ℝ R f)

theorem pairing_apply (f g : R) : (pairing f g : ℂ) = B f g := rfl

theorem axes : LinearIndependent ℝ Moments.axis := by
  refine linearIndependent_iff'.mpr ?_
  intro s a h i hi
  have he (j : ℕ) : pairing (Moments.axis i) (Moments.axis j) = if j = i then 1 else 0 := by
    apply Complex.ofReal_injective
    rw [pairing_apply]
    split
    · next e => subst j; rw [axis_unit,Complex.ofReal_one]
    · next e => rw [axis_orth (Ne.symm e),Complex.ofReal_zero]
  have e := congrArg (pairing (Moments.axis i)) h
  simpa only [map_sum,map_smul,smul_eq_mul,he,mul_ite,mul_one,mul_zero,map_zero,
    Finset.sum_ite_eq',if_pos hi] using e

theorem fresh (S : Finset R) : ∃ f : R, B f f = 1 ∧ ∀ g ∈ S, B g f = 0 := by
  let L : R →ₗ[ℝ] (S → ℝ) := LinearMap.pi fun g => pairing g.val
  have hn : ¬ Function.Injective L := by
    intro h
    letI : FiniteDimensional ℝ R := FiniteDimensional.of_injective L h
    letI := axes.finite
    exact _root_.not_finite ℕ
  obtain ⟨u,v,e,h⟩ := Function.not_injective_iff.mp hn
  let g := u-v
  have hg : g ≠ 0 := sub_ne_zero.mpr h
  have hp := Weight.lapse_square_pos hg
  let b := Real.sqrt (avg (g^2))
  have hb : b ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  refine ⟨b⁻¹ • g,?_,?_⟩
  · rw [B_smul,B_symm,B_smul,← mul_assoc,← sq,← Complex.ofReal_pow,B,← sq,
      ← Complex.ofReal_mul,inv_pow,show b^2 = avg (g^2) from Real.sq_sqrt hp.le,
      inv_mul_cancel₀ hp.ne',Complex.ofReal_one]
  · intro f hf
    have hz : pairing f g = 0 := (map_sub (pairing f) u v).trans (sub_eq_zero.mpr (congrFun e ⟨f,hf⟩))
    rw [B_smul,← pairing_apply,hz,Complex.ofReal_zero,mul_zero]

theorem supported (p : P) :
    ∃ S : Finset R, ∀ f, (∀ g ∈ S, B g f = 0) → d f p = 0 := by
  classical
  induction p using polys_induction with
  | constant z => exact ⟨∅,fun f _ => d_lit f z⟩
  | add p q hp hq =>
    obtain ⟨S,hS⟩ := hp
    obtain ⟨T,hT⟩ := hq
    refine ⟨S ∪ T,fun f h => ?_⟩
    rw [map_add,hS f (fun g hg => h g (Finset.mem_union_left _ hg)),
      hT f (fun g hg => h g (Finset.mem_union_right _ hg)),add_zero]
  | step g p hp =>
    obtain ⟨S,hS⟩ := hp
    refine ⟨insert g S,fun f h => ?_⟩
    rw [d_step,h g (Finset.mem_insert_self _ _),hS f (fun a ha => h _ (Finset.mem_insert_of_mem ha)),
      zero_smul,mul_zero,add_zero]

theorem spare (S : Finset P) : ∃ f : R, B f f = 1 ∧ ∀ p ∈ S, d f p = 0 := by
  classical
  choose T hT using supported
  obtain ⟨f,hf,h⟩ := fresh (S.biUnion T)
  exact ⟨f,hf,fun p hp => hT p f fun g hg => h g (Finset.mem_biUnion.mpr ⟨p,hp,hg⟩)⟩

theorem auxiliary (S : Finset P) (c : P) (q : ℂ[X]) :
    ∃ b : P, ∀ p ∈ S, poly (b*p) = q * poly (c*p) := by
  classical
  obtain ⟨f,hf,h⟩ := spare (S.image (fun p => c*p))
  refine ⟨probeAt f q * c,fun p hp => ?_⟩
  rw [mul_assoc,poly_probe_mul hf (h _ (Finset.mem_image_of_mem _ hp))]
#print axioms pairing_apply
#print axioms axes
#print axioms fresh
#print axioms supported
#print axioms spare
#print axioms auxiliary
end ADM.Quantum.HalfFock.Insertion
