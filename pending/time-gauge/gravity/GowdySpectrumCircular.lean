import GowdySpectrumComplete

/-!
# Circular modes

The two real Fourier components at a frequency form two oscillators.
A unitary change of coherent labels turns the rotation of those real
components into opposite phase rotations on the two circular modes.
-/
noncomputable section
namespace ADM.Gowdy.Operator.Spectrum
open MeasureTheory Weyl Physical Renorm Product Filter UV
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2048

namespace Circular

def a := Real.sqrt (1/2)

theorem a_sq : 2 * a^2 = 1 := by
  rw [a,Real.sq_sqrt (by norm_num)]
  norm_num

def polar (z : Label) : Label :=
  ⟨a*(z.q-z.s),a*(z.p+z.r),a*(z.q+z.s),a*(z.p-z.r)⟩

theorem polar_surj : Function.Surjective polar := by
  rintro ⟨q,p,r,s⟩
  refine ⟨⟨a*(q+r),a*(p+s),a*(p-s),a*(r-q)⟩,?_⟩
  simp only [polar,Label.mk.injEq]
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination q * a_sq
  · linear_combination p * a_sq
  · linear_combination r * a_sq
  · linear_combination s * a_sq

theorem polar_symp (z w : Label) :
    Label.symp (polar z) (polar w) = Label.symp z w := by
  simp only [Label.symp,polar]
  linear_combination (z.p*w.q-z.q*w.p + (z.s*w.r-z.r*w.s)) * a_sq

theorem polar_distance (z w : Label) :
    Label.distanceSq (polar z) (polar w) = Label.distanceSq z w := by
  simp only [Label.distanceSq,polar]
  linear_combination ((w.q-z.q)^2+(w.p-z.p)^2+((w.r-z.r)^2+(w.s-z.s)^2)) * a_sq

theorem polar_origin : polar origin = origin := by simp [polar,origin]

theorem first (z : Label) : fstZ (polar z) = (a:ℂ) * (fstZ z + Complex.I * sndZ z) := by
  simp only [fstZ,sndZ,polar,label]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem second (z : Label) : sndZ (polar z) = (a:ℂ) * (fstZ z - Complex.I * sndZ z) := by
  simp only [fstZ,sndZ,polar,label]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem polar_overlap (z w : Label) :
    Operator.overlap (polar z) (polar w) = Operator.overlap z w := by
  have h : 2 * (a:ℂ)^2 = 1 := by exact_mod_cast a_sq
  simp only [Operator.overlap,first,second,map_mul,map_add,map_sub,Complex.conj_ofReal,
    Complex.conj_I]
  linear_combination (conj (fstZ z) * fstZ w + conj (sndZ z) * sndZ w) * h -
    (2 * (a:ℂ)^2 * conj (sndZ z) * sndZ w) * Complex.I_sq

theorem first_rot (θ : ℝ) (z : Label) :
    fstZ (polar (Label.rot θ z)) = phase (-θ) * fstZ (polar z) := by
  rw [first,first,fstZ_rot,sndZ_rot,phase,Complex.exp_mul_I,Complex.ofReal_neg,
    Complex.cos_neg,Complex.sin_neg,←Complex.ofReal_cos,←Complex.ofReal_sin]
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem second_rot (θ : ℝ) (z : Label) :
    sndZ (polar (Label.rot θ z)) = phase θ * sndZ (polar z) := by
  rw [second,second,fstZ_rot,sndZ_rot,phase,Complex.exp_mul_I,
    ←Complex.ofReal_cos,←Complex.ofReal_sin]
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem exists_transform : ∃ V : Unitary₂, ∀ z, V (coherent z) = coherent (polar z) := by
  refine gram₂ coherent_total (coherent_total.reindex polar polar_surj) fun z w => ?_
  simp only [coherent_gram,polar_symp,polar_distance]

def transform : Unitary₂ := exists_transform.choose

theorem transform_coherent (z : Label) : transform (coherent z) = coherent (polar z) :=
  exists_transform.choose_spec z

theorem transform_vacuum : transform vacuum₂ = vacuum₂ := by
  rw [←coherent_origin,transform_coherent,polar_origin]

def state (j : ℕ × ℕ) := transform.symm (Ladder.axis j)

theorem state_vacuum : state (0,0) = vacuum₂ := by
  rw [state,Ladder.axis,Ladder.basis_zero]
  exact transform.symm_apply_eq.mpr transform_vacuum.symm

theorem orthonormal : Orthonormal ℂ state := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [state,state,LinearIsometryEquiv.inner_map_map,orthonormal_iff_ite.mp Ladder.axis_orthonormal]

theorem total : Total₂ state := by
  rw [total₂_iff]
  let K := (Submodule.span ℂ (Set.range state)).topologicalClosure
  have hc : IsClosed (K : Set H₂) := Submodule.isClosed_topologicalClosure _
  apply eq_top_iff.mpr
  intro x _
  obtain ⟨y,rfl⟩ := transform.symm.surjective x
  refine Ladder.axis_total.induction (fun z => transform.symm z ∈ K)
    (hc.preimage transform.symm.continuous)
    (by simpa only [map_zero] using K.zero_mem)
    (fun a b ha hb => by simp only [map_add]; exact K.add_mem ha hb)
    (fun c a ha => by simp only [map_smul]; exact K.smul_mem _ ha) ?_ y
  intro i
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i,rfl⟩)

#print axioms polar_overlap
#print axioms first_rot
#print axioms second_rot
#print axioms orthonormal
#print axioms total
end Circular
end ADM.Gowdy.Operator.Spectrum
