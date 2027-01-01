import GowdyVolumeConvexBase
import TorusUnitarySplit

/-! # The invariant part of the kernel of V

The intersection of the kernels of all V Tⁿ is the largest T-invariant
subspace killed by V. If V kills a trajectory on any open interval at
nonzero scale, differentiating repeatedly puts the state in this same
closed subspace. The exact evolution then stays in it globally.
-/
noncomputable section
namespace ADM.Gowdy.VolumeConvex
open Filter Set VolumeProp
open ADM.Quantum.TorusUnitary
attribute [local instance] Path.realE
open VolumeAccel
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {A : Model E} {T V : E →L[ℂ] E}


def nullSpace (T V : E →L[ℂ] E) : Submodule ℂ E :=
  ⨅ n : ℕ, LinearMap.ker (V * T^n)

omit [CompleteSpace E] in
theorem mem_nullSpace {x : E} : x ∈ nullSpace T V ↔ ∀ n : ℕ, V ((T^n) x) = 0 := by
  rw [nullSpace,Submodule.mem_iInf]
  exact forall_congr' fun _ => LinearMap.mem_ker

omit [CompleteSpace E] in
theorem nullSpace_closed (T V : E →L[ℂ] E) : IsClosed (nullSpace T V : Set E) := by
  rw [nullSpace,Submodule.coe_iInf]
  exact isClosed_iInter fun _ => ContinuousLinearMap.isClosed_ker _

omit [CompleteSpace E] in
theorem nullSpace_zero {x : E} (hx : x ∈ nullSpace T V) : V x = 0 := by
  simpa only [pow_zero,ContinuousLinearMap.one_apply] using mem_nullSpace.mp hx 0

omit [CompleteSpace E] in
theorem nullSpace_invariant {x : E} (hx : x ∈ nullSpace T V) : T x ∈ nullSpace T V := by
  refine mem_nullSpace.mpr fun n => ?_
  simpa only [pow_succ,ContinuousLinearMap.mul_apply] using mem_nullSpace.mp hx (n+1)

theorem Split.ham_of_zero (h : Split A T V) {x : E} (hx : V x = 0) (k t : ℝ) :
    ham A k t x = k⁻¹ • T x := by
  simp only [ham,h.P,h.C,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,hx,smul_zero,add_zero,zero_add]

theorem Split.evolve_null (h : Split A T V) {x : E} (hx : x ∈ nullSpace T V)
    (k a b : ℝ) : U A k a b x ∈ nullSpace T V := by
  let W := nullSpace T V
  letI : IsClosed (W : Set E) := nullSpace_closed T V
  letI : CompleteSpace W := IsClosed.completeSpace_coe
  let B : W →L[ℂ] W :=
    (T.comp W.subtypeL).codRestrict W fun y => nullSpace_invariant y.property
  have hB : IsSelfAdjoint B := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro u v
    exact h.T_sa.isSymmetric (u:E) (v:E)
  let D : Path W := ⟨fun _ => k⁻¹ • B,continuous_const,
    fun _ => IsSelfAdjoint.smul (show IsSelfAdjoint k⁻¹ from rfl) hB⟩
  have he (t : ℝ) (u : W) :
      W.subtypeL (D.H t u) = (path A k⁻¹).H t (W.subtypeL u) :=
    (h.ham_of_zero (nullSpace_zero u.property) k t).symm
  have hu : W.subtypeL (D.evolve 1 a b ⟨x,hx⟩) = U A k a b x :=
    Path.map_evolve (A := D) (D := path A k⁻¹) W.subtypeL he 1 a b ⟨x,hx⟩
  rw [← hu]
  exact (D.evolve 1 a b ⟨x,hx⟩).property

theorem Split.evolve_null_iff (h : Split A T V) (x : E) (k a b : ℝ) :
    U A k a b x ∈ nullSpace T V ↔ x ∈ nullSpace T V := by
  refine ⟨fun hu => ?_, fun hx => h.evolve_null hx k a b⟩
  simpa only [VolumeProp.comp,VolumeProp.self] using h.evolve_null hu k b a

/-- Vanishing on an open interval already forces all the static
operator powers into the kernel. -/
theorem Split.null_of_interval (h : Split A T V) {x : E} {k a l r : ℝ}
    (hk : k ≠ 0) (hlr : l < r)
    (hz : ∀ t ∈ Ioo l r, V (U A k a t x) = 0) : x ∈ nullSpace T V := by
  have hind (n : ℕ) (t : ℝ) (ht : t ∈ Ioo l r) : V ((T^n) (U A k a t x)) = 0 := by
    induction n generalizing t with
    | zero => simpa only [pow_zero,ContinuousLinearMap.one_apply] using hz t ht
    | succ n ih =>
      let Q := V * T^n
      let f := fun b => Q (U A k a b x)
      have he : f =ᶠ[𝓝 t] fun _ => (0:E) := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu using ih u hu
      have hd : HasDerivAt f (Q ((-Complex.I) • ham A k t (U A k a t x))) t :=
        (Q.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt _ (VolumeProp.derivative A k a t x)
      have heq := hd.unique ((hasDerivAt_const t (0:E)).congr_of_eventuallyEq he)
      rw [h.ham_of_zero (hz t ht),← Complex.coe_smul,map_smul,map_smul] at heq
      have hq := (smul_eq_zero.mp heq).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
      have hq' := (smul_eq_zero.mp hq).resolve_left
        (Complex.ofReal_ne_zero.mpr (inv_ne_zero hk))
      rw [pow_succ,ContinuousLinearMap.mul_apply]
      exact hq'
  obtain ⟨t,ht⟩ := exists_between hlr
  exact (h.evolve_null_iff x k a t).mp (mem_nullSpace.mpr fun n => hind n t ht)

theorem Split.zero_everywhere (h : Split A T V) {x : E} {k a l r : ℝ}
    (hk : k ≠ 0) (hlr : l < r) (hz : ∀ t ∈ Ioo l r, V (U A k a t x) = 0)
    (b : ℝ) : V (U A k a b x) = 0 :=
  nullSpace_zero (h.evolve_null (h.null_of_interval hk hlr hz) k a b)

#print axioms nullSpace
#print axioms mem_nullSpace
#print axioms nullSpace_closed
#print axioms nullSpace_zero
#print axioms nullSpace_invariant
#print axioms Split.ham_of_zero
#print axioms Split.evolve_null
#print axioms Split.evolve_null_iff
#print axioms Split.null_of_interval
#print axioms Split.zero_everywhere

end ADM.Gowdy.VolumeConvex
